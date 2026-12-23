"""Exercise the one-sided row criterion, including rejected inputs."""

from __future__ import annotations

import json
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

from free_bms import tables, parse
from free_row_le import constraints, witness
from free_rows import compress

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def check(full=False, lean=False):
    tests = Counter()
    todo = []

    def flush():
        if not todo:
            return
        if lean:
            out = build.run("RowLEProbe", "".join(json.dumps(d) + "\n" for d, _ in todo))
            for (d, e), a in zip(todo, out, strict=True):
                assert json.loads(a) is e, (d, e, a)
        todo.clear()

    def emit(d, expected=True):
        assert d is not None
        tests["pass" if expected else "fail"] += 1
        todo.append((d, expected))
        if len(todo) >= 15000:
            flush()
            print(tests, flush=True)

    rng = Random(31415)
    for h, n in [(2, 5), (3, 4), (4, 3)] if full else [(2, 3), (3, 3)]:
        for p in tables(h, n):
            tests["sources"] += 1
            c = constraints(p)
            x = c.least()
            assert x is not None and c.fits(x)
            r = c.build(x)
            if r != compress(p):
                tests["new_compact"] += 1
            cnt = 0
            for y in c.assignments():
                cnt += 1
                assert all(x[e] <= y[e] for e in c.tags)
                q = c.build(y)
                assert c.least(q) == y
                if q == p:
                    continue
                tests["alternatives"] += 1
                emit(c.witness(q))
            assert cnt > 0
    for h, n in [(2, 3), (3, 2)]:
        for p, q in product(tables(h, n), repeat=2):
            c = constraints(p)
            candidates = [
                x
                for x in c.assignments()
                if all(q[i - 1][s - 1] == p[i - 1][r - 1] for (i, r), s in x.items())
            ]
            sol = c.least(q)
            assert (sol is None) == (not candidates)
            if candidates:
                assert sol in candidates
                assert all(all(sol[e] <= x[e] for e in sol) for x in candidates)
                emit(c.witness(q))
            tests["brute"] += 1
    for _ in range(600 if full else 40):
        h, n = rng.randint(1, 7), rng.randint(1, 10)
        p = tuple(
            tuple(rng.randrange(i) if rng.random() < 0.5 else 0 for _ in range(h))
            for i in range(1, n + 1)
        )
        c = constraints(p)
        q = c.build(c.least())
        v = tuple(tuple(t or rng.randrange(i) for t in a) for i, a in enumerate(q, 1))
        d = c.witness(v)
        if v != q:
            tests["extra"] += 1
        emit(d)
        if c.tags:
            i, r = rng.choice(c.tags)
            a = c.witness(v)
            a[1][1][0][i - 1][r - 1] = 0
            emit(a, False)
            a = c.witness(v)
            a[1][1][1].clear()
            emit(a, False)
    # Without the inherited-edge condition one would allow this reversal.
    p = parse("00 11 20")
    q = parse("00 11 02")
    assert witness(p, q) is None
    fake = (
        p,
        (q, ([[0, 0], [1, 2], [2, 0]], [(2, (1, (1, 1))), (2, (2, (2, 1))), (3, (1, (2, 2)))])),
    )
    emit(fake, False)
    flush()
    print("OK", tests, "lean", lean)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--lean", action="store_true")
    args = cli.parse_args()
    check(args.full, args.lean)
