"""Test all local transformations in the chain lower bound, with optional Lean replay."""

from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys

from free_bms import expand, fmt, marked, validate
from free_jchain import (
    C,
    ONE,
    Tag,
    boost,
    bound,
    concrete,
    expose_j,
    fresh,
    main_body,
    normal,
    primary,
    program,
    read_p,
    step,
    w,
    x,
)

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def sample(rng, L):
    hist = tuple((rng.randrange(5) if i < L else 0, rng.randrange(3)) for i in range(L + 1))

    def choose(i):
        return tuple(j for j in range(i) if rng.randrange(3))

    t = [Tag(0, "J", L, 0, choose(L))]
    high = [0]
    for j in range(1, rng.randrange(2, 10)):
        f = rng.randint(1, j)
        typ = rng.randrange(12)
        i = rng.randint(0, L)
        h = rng.randint(0, hist[i][0])
        if typ == 0:
            c = t[0]
        elif typ < 4:
            c = Tag(f, "J", i, h, choose(i))
        elif typ == 4:
            c = Tag(f, "H", i, 0, choose(i))
        elif typ < 8:
            via = rng.randrange(-1, i) if typ > 5 else None
            c = Tag(f, "P", i, h, choose(i if via is None else via), via)
        else:
            c = (f, rng.randint(0, j), rng.choice(high))
            high.append(j + 1)
        t.append(c)
    return hist, tuple(t)


def check(full, lean):
    counts = Counter()
    rng = Random(324412)
    batch = []

    def drain():
        if batch:
            ans = build.run("ReturnProbe", "".join(json.dumps(c.wire()) + "\n" for c in batch))
            for line, c in zip(ans, batch, strict=True):
                assert json.loads(line) is True, c
                counts["lean"] += 1
            batch.clear()
            print("checked", counts["lean"], flush=True)

    def run(generator):
        while True:
            try:
                c = next(generator)
            except StopIteration as done:
                return done.value
            counts["map"] += 1
            if lean:
                batch.append(c)
                if len(batch) >= 1600:
                    drain()

    goal = bound()
    assert fmt(goal) == "000 111 110 333 300 500"
    for n in range(2, 10 if full else 5):
        d = expand(C, n)
        assert d[:2] == C[:2] and d[2:] == tuple((0, j, 1) for j in range(2, n + 2))
        assert normal(x(ONE, n)) < goal
        for k in range(5 if full else 2):
            for m in range(4 if full else 2):
                hist, u = run(primary(n, k, m))
                assert u == main_body(k, m)
                if m:
                    assert marked(program(hist, u))
                counts["main"] += 1
            a = ONE
            for _ in range(k):
                a = x(a, n - 1)
            assert normal(a) < normal(step(x(a, 0))) < normal(x(ONE, n))
            counts["growth"] += 1
    for a in (ONE, x(ONE, 0), x(ONE, 1)):
        for j in range(1, 6 if full else 3):
            wj = w(a, j)
            for k in range(4):
                b = a
                for _ in range(k + 1):
                    b = w(b, j - 1)
                assert expand(wj, k) == b
                counts["iteration"] += 1
    print("chains", counts, flush=True)
    for _ in range(2100 if full else 160):
        hist, t = sample(rng, rng.randrange(6))
        u = concrete(hist, t)
        validate(u)
        program(hist, t)
        k = rng.randrange(4)
        a = t[-1]
        if not isinstance(a, Tag):
            nh, nt = run(fresh(hist, t, k))
            counts["ordinary"] += 1
            if nt.count(t[0]) >= 3:
                counts["extra zeros"] += 1
        elif not a.f:
            counts["spare"] += 1
            continue
        elif a.kind == "J":
            nh, nt = run(expose_j(hist, t, k))
            counts["J+" if a.j else "J0"] += 1
            if a.j and k:
                counts["inserted"] += k
        elif a.kind == "P":
            nh, nt = run(read_p(hist, t))
            counts["P"] += 1
            if a.via is not None:
                counts["earlier P"] += 1
        else:
            nh, nt = run(boost(hist, t, k + 1))
            counts["H"] += 1
        validate(concrete(nh, nt))
        program(nh, nt)
    drain()
    assert all(counts[n] for n in ("J+", "J0", "ordinary", "extra zeros", "earlier P", "H"))
    print("OK", counts)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--lean", action="store_true")
    args = cli.parse_args()
    check(args.full, args.lean)
