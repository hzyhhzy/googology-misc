"""Recompute the local forest comparisons and all lower-bound maps."""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys

from free_bms import expand, fmt
from free_epsilon import iterate
from free_jpacket import chain, first
from free_jstack import (
    J,
    O,
    ONE,
    U,
    HEAD,
    Stack,
    answer,
    bound,
    increase,
    join,
    local,
    main_term,
    normal,
    orbit,
    realize,
    replace_j,
    replenish,
    step,
)

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def make_body(anc, pos, l, rng, positive=False):
    t = []
    refs = [] if positive else [0]
    top = [0]
    for j in range(l):
        i = pos + j
        f = rng.choice(refs) if refs else 0
        typ = rng.randrange(6) if refs else 0
        if typ == 0:
            c = (f, anc[-1], anc[-1])
        elif typ < 3:
            c = (f, rng.choice(anc), 0)
        else:
            c = (f, rng.choice([0] + refs), rng.choice(top))
            top.append(i)
        t.append(c)
        refs.append(i)
    return tuple(t)


def make_stack(size, rng):
    p = ()
    roots = []
    path = ()
    prev = ()
    for j in range(size):
        b = len(p) + 1
        s = rng.choice((0,) + path)
        path = (path[: path.index(s) + 1] if s else ()) + (b,)
        f = rng.choice((0,) + prev)
        p = join(p + ((f, s, 0),), U, b)
        roots.append(b)
        t = make_body(path, b + HEAD, rng.randint(0, 7), rng)
        prev = tuple(range(b + HEAD, b + HEAD + len(t)))
        p += t
    return Stack(p, tuple(roots))


def check(full, lean):
    r, z = bound()
    y = answer()
    assert iterate(ONE, y) == iterate(z, y) == y
    assert fmt(y) == "000 111 110 333 300 110 666 110 888"
    d = Counter()
    rng = Random(75567)
    for i in range(12):
        assert normal(orbit(i)) < normal(orbit(i + 1)) < r
        q = main_term(i)
        assert q.p == first(i).target
        plain = (J,) + tuple((v + 1, v + 1, 0) for v in range(1, i + 1))
        assert local(plain) == join(step(r), chain(i))
        assert expand(step(z), i) == join(z, chain(i + 1))
        assert normal(join(z, chain(i))) < y
        d["main"] += 1
    print("main", d, flush=True)
    for t in ((), (O,), (J, O), (J, (1, 0, 0)), (J, (2, 2, 2)), (J, (2, 1, 0), (2, 2, 3))):
        try:
            local(t)
        except ValueError:
            d["invalid"] += 1
        else:
            raise AssertionError(t)
    for i in range(2200 if full else 90):
        q = make_stack(rng.randint(1, 10), rng) if i % 7 else main_term(i % 5)
        for _ in range(35 if full else 12):
            op = q.op()
            d[op] += 1
            if op == "base":
                assert q.p == step(ONE)
                break
            if op == "H" and q.p[-1][1] != q.roots[-1]:
                d["ancestor-H"] += 1
            k = rng.randrange(4) if len(q.p) < 70 and len(q.roots) < 12 else 0
            if k and op == "H" and q.p[-1][1] != q.roots[-1]:
                d["ancestor-copy"] += 1
            val = q.check_move(k)
            assert val.p == (q.p if op == "pop" else expand(q.p, k))
            q = val
        if (i + 1) % 500 == 0:
            print("forest", i + 1, d, flush=True)
    assert d["ancestor-copy"] and d["J"] and d["pop"]
    print("forest done", d, flush=True)
    batch = []

    def drain():
        if batch:
            lines = build.run("ReturnProbe", "".join(json.dumps(w.wire()) + "\n" for w in batch))
            for v, w in zip(lines, batch, strict=True):
                assert json.loads(v) is True, w
                d["lean"] += 1
            batch.clear()
            print("checked", d["lean"], flush=True)

    def note(w):
        d["map"] += 1
        if lean:
            batch.append(w)
            if len(batch) >= 2000:
                drain()

    for i in range(2600 if full else 100):
        t = make_body((1,), 2, rng.randint(2, 14), rng, True)
        t = tuple(J if c[1:] == (1, 1) and rng.randrange(4) == 0 else c for c in t[:-1]) + (t[-1],)
        code = local(t)
        for n in (None, rng.randrange(6)):
            k = rng.randrange(4)
            if t[-1][1:] == (1, 1):
                u, w = replace_j(t, n)
                note(w)
                d["lower-J"] += 1
                assert code == local(u)
            elif t[-1][1:] == (1, 0):
                for w in increase(t, n, k):
                    note(w)
                d["lower-H"] += 1
            else:
                tk = expand(ONE + t, k)[1:]
                if tk.count(J) > 1:
                    d["extra-J0"] += 1
                assert expand(code, k) == local(tk)
                assert expand(realize(t, n), k) == realize(tk, n)
                for w in replenish(t, n, k):
                    note(w)
                d["lower-ordinary"] += 1
    drain()
    print("OK", d)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--lean", action="store_true")
    args = cli.parse_args()
    check(args.full, args.lean)
