"""Regression, turn and input-weight checks for free_charges."""

from __future__ import annotations

from collections import Counter
from random import Random
from sys import argv
import free_call_counts as d
from free_bms import expand, turn, marked, tables, parse, fmt
from free_charges import (
    ONE,
    OMEGA,
    SMALL,
    TEST,
    LIMIT,
    epsilon,
    old,
    strict,
    add,
    omega,
    projection,
    normalize,
    show,
    encode,
    root,
    approach,
    sup,
    series,
    active,
)
from free_omega_towers import evaluate
from free_epsilon import iterate
from check_free_finite import physical
from check_free_polynomial import earlier
from marked_fast import solve
from parents import standard

B = parse("00 11 20 33")


def reference(p, m, b, expected):
    ans = projection(p, m, b)
    assert ans == (expected if expected < B else None), (p, m, b, ans, expected)
    counts["reference", ans is None] += 1


def special():
    assert B == iterate(parse("00"), parse("00 11"))
    assert normalize(B) is None
    for h in range(1, 26):
        p = parse("00 11") + tuple((j, 0) for j in range(2, h + 2))
        assert normalize(p) == p
        counts["tower"] += 1
    for s, v in (
        ("00 10 02 33 41 20", "00 11 20 30 40"),
        ("00 11 02 33 20 04", "00 11 20 30 40"),
        ("00 11 02 33 20 35", "00 11 20 30 40"),
        ("00 10 11 20 11 52 40", "00 11 20 30 40"),
        ("00 10 11 20 11 12 40", "00 11 20 30"),
        ("00 10 11 20 10 52 40 70", "00 11 20 30 40 50"),
        ("00 11 20 30 20 02 60 50", "00 11 20 30 20 50"),
        ("00 11 20 30 20 12 60 50", "00 11 20 30 30"),
    ):
        p = parse(s)
        a = parse(v)
        for k in range(3):
            assert normalize(p) == a and normalize(expand(p, 2)) < a
            counts["special"] += 1
            p = turn(p)
    for j in range(1, 9):
        x = LIMIT
        for t in range(j, j + 5):
            y = approach(x, t)
            assert y < x and sup(y, t) == x
            counts["nested"] += 1
            x = y
    print(counts, flush=True)


def random_trials(total, *, reader=None, previous=d, cap=B, seed=443232, earlier_limit=None):
    import free_charges

    reader = reader or free_charges
    root, projection, normalize = reader.root, reader.projection, reader.normalize
    if earlier_limit is None:
        earlier_limit = reader.encode(previous.LIMIT)
    r = Random(seed)
    S = Counter()
    for i in range(total):
        n = r.randrange(5, 12)
        p = [(0, 0), r.choice(((1, 1), (1, 1), (0, 1), (1, 0), (0, 0)))]
        for k in range(3, n + 1):
            p.append(
                (r.randrange(k) if r.randrange(4) else 0, r.randrange(k) if r.randrange(3) else 0)
            )
        if i % 3 != 0:
            p[r.randrange(2, n - 2)] = (2, r.choice((0, 0, 0, 0, 1)))
            p[-1] = (r.randrange(3, n), 0)
        p = tuple(p)
        m = frozenset(
            j for j, (f, g) in enumerate(p, 1) if f == 0 and (i % 3 == 1 or r.randrange(2))
        ) or frozenset((1,))
        b = r.randrange(n) if i % 3 == 0 else 0
        try:
            z = projection(p, m, b)
            if z is not None:
                S["solved"] += 1
                assert standard(z) and z < cap
                S["new"] += z >= earlier_limit
            if i % 4 == 0:
                a = previous.projection(p, m, b)
                assert a == (z if z is not None and z < earlier_limit else None), ("old", a, z)
            if marked(p):
                a = solve(p).answer
                assert normalize(p) == (a if a < cap else None), ("marked", fmt(a), normalize(p))
                S["marked"] += 1
            if any(p[-1]):
                f, g = p[-1]
                q = turn(p)
                a = g or f
                marks = m | {j + n - a for j in m if a < j < n or j == a and not g}
                if n in m:
                    marks |= {len(q)}
                v = projection(q, marks, b)
                assert z == v, ("turn", z, v)
                S["turn"] += 1
                if i % 2 == 1 and (f, g) != (1, 0):
                    y1 = root(p, (ONE,) * n)
                    y2 = root(q, (ONE,) * len(q))
                    assert (y1 and y1[: 1 + (a > 1)]) == (y2 and y2[: 1 + (a > 1)]), (
                        "root",
                        y1,
                        y2,
                    )
                    S["root"] += 1
                if i % 5 == 0 and z:
                    q = expand(p, 2)
                    marks = m | {
                        j + l * (n - a) for j in m for l in (1, 2) if a < j < n or j == a and not g
                    }
                    if n in m:
                        marks |= {n, n + n - a}
                    marks = frozenset(j for j in marks if j <= len(q) and not q[j - 1][0])
                    v = projection(q, marks, b)
                    assert v is not None and v <= z, ("expansion", z, v, fmt(q), marks)
                    S["exp"] += 1
        except:
            print(i, fmt(p), m, b, S)
            raise
        if i % 4000 == 3999:
            print(i, S, flush=True)
    print("OK", S)


def weighted(total):
    r = Random(27329)
    C = Counter()
    for j in range(total):
        n = r.randrange(5, 10)
        p = [(0, 0), r.choice([(1, 1), (0, 1), (1, 0), (0, 0)])]
        if j % 3:
            p.append((1, 1))
        while len(p) < n - 1:
            k = len(p) + 1
            p.append(
                (r.choice([0, 1, 2, r.randrange(k), k - 1]), r.choice([0, 0, 1, 2, r.randrange(k)]))
            )
        p[r.randrange(2, n - 1)] = (2, 0)
        p = tuple(p) + ((r.randrange(3, n), 0),)
        a = r.choice(
            [
                ONE,
                OMEGA,
                omega(OMEGA),
                omega(omega(OMEGA)),
                add(ONE, ONE),
                add(OMEGA, ONE),
                SMALL,
                TEST,
            ]
        )
        w = (ONE,) * (n - 1) + (a,)
        try:
            x = root(p, w)
            q, m, b = physical(p, w, {1}, 0)
            y = root(q, (ONE,) * len(q))
            assert (x and x[:2]) == (y and y[:2]), ("weight", x, y)
            C["small" if x else "big"] += 1
            if x and j % 3:
                q = turn(p)
                v = root(q, (ONE,) * len(q))
                z = root(p, (ONE,) * n)
                assert v[:2] == z[:2], ("turn", v, z)
                C["turn"] += 1
                s = epsilon(add(omega(OMEGA), ONE))
                bs = encode(old(s))
                q = bs + tuple(tuple(i + len(bs) - 1 if i > 1 else i for i in c) for c in p[1:])
                y = root(q, (ONE,) * len(q))
                assert y and strict(y.value) == max(strict(z.value), add(strict(s), z.shift)), (
                    "seed",
                    z,
                    y,
                )
                C["seed"] += 1
            if j % 5 == 2 and a < SMALL:
                z = add(approach(SMALL, 1), ONE)
                v = root(p, w[:-1] + (z,), 2)
                if v:
                    for i in range(n + 2, n + 5):
                        u = root(p, w[:-1] + (evaluate(z, {1: i}),))
                        assert u and evaluate(v.value, {1: i}) == u.value, (
                            i,
                            show(v.value),
                            show(u.value) if u else None,
                        )
                        C["sym"] += 1
        except:
            print(j, fmt(p), show(a), C)
            raise
        if j % 2000 == 1999:
            print(j, C, flush=True)
    print(C)


def six():
    """Cross-check against the solver as it was before this cutoff was added."""
    from unittest.mock import patch
    import free_projection
    import free_solver

    with patch.object(free_solver, "free_cutoff", d), patch.object(
        free_projection, "free_cutoff", d
    ):
        _six(free_solver.normalize)


def _six(sol):

    K = encode(d.LIMIT)
    S = Counter()
    for i, p in enumerate(tables(2, 6)):
        try:
            y = normalize(p)
            z = d.normalize(p)
            assert z == (y if y is not None and y < K else None), (fmt(p), y, z)
            if z is not None:
                S["old"] += 1
            elif y is not None:
                S["new"] += 1
            else:
                S["big"] += 1
            if i % 50000 == 0:
                print(i, S, flush=True)
            if z is not None or (y is None and i % 29):
                continue
            a = sol(p, budget=0)
            if a:
                if y is not None:
                    assert y == a.answer, (fmt(p), fmt(y), fmt(a.answer), a.proof[:2])
                else:
                    assert a.answer >= parse("00 11 20 33"), (fmt(p), fmt(a.answer))
                S["cross" if y else "bigcross"] += 1
            elif y:
                a = sol(p, budget=1)
                assert a and a.answer == y, (fmt(p), fmt(y), a)
                S["one-step"] += 1
        except:
            print(i, fmt(p), S)
            raise
    print(S)


if __name__ == "__main__":
    counts = Counter()
    full = "--full" in argv
    if "--width6" in argv:
        six()
    else:
        special()
        earlier(full, reference)
        print(counts, flush=True)
        random_trials(60000 if full else 500)
        weighted(20000 if full else 200)
