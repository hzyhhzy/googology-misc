"""Cofinal-parameter, cutoff, and small-table checks up to zeta_0."""

from __future__ import annotations
from collections import Counter
from random import Random
from sys import argv
from unittest.mock import patch

from check_free_charges import random_trials
from check_free_polynomial import earlier
import free_charges as old
import free_zeta as z
from free_bms import parse, fmt, tables, expand, turn
from free_decide import opened, _single
from free_finite import feedback, mixed, FIRST
from free_blocks import step, series
from free_nested_index import epsilon, strict, read, left_difference
from free_omega_towers import (
    ONE,
    OMEGA,
    ZERO,
    add,
    omega,
    log,
    approach,
    sup,
    lead,
    evaluate,
    show,
)
from free_zeta import active, root, normalize, projection, encode, LIMIT
from parents import standard

PI = epsilon()
XI = epsilon(PI)
BOUND = parse("00 11 20 33")
SIX = tuple(
    map(
        parse,
        (
            "00 10 00 33 41 22",
            "00 10 01 33 41 22",
            "00 10 02 33 41 22",
            "00 11 20 01 42 33",
            "00 11 20 02 41 33",
            "00 11 20 02 44 33",
        ),
    )
)
counts = Counter()


def boundary_cases():
    """Check both sides of epsilon_(epsilon_0) using only the previous reader.

    The first three have X=epsilon_0. In the last three only unmodified
    (1,1) heads can fire on the first colour, epsilon_0 times. See section 8.
    """
    for p in SIX:
        assert old.normalize(p) is None and old.normalize(p[:-1]) is not None
        weights = (ONE,) * 6
        u = opened(p)
        assert u.marks == FIRST
        assert old.regular(p, weights, 1) == PI
        live = u.packets & _single(u.table, u.marks)
        if p[1] == (1, 0):
            assert not live and old.root(p, weights).value == PI
            y = PI
            m = frozenset({3})
        else:
            assert p[1] == (1, 1) and live == FIRST and not feedback(u.table)
            y = XI
            m = frozenset({4})
        assert m | FIRST == {i for i, (f, g) in enumerate(p, 1) if not f}
        v = add(approach(log(y), 1), ONE)
        q, w, groups = mixed(p, weights, m, v)
        results = [step(q, w, g, old.active, 2) for g in groups]
        assert all(a is not None and a < XI for a in results)
        assert sup(results[2], 1) == XI
        assert normalize(p) == BOUND
        for k in range(4):
            q = expand(p, k)
            a = old.normalize(q)
            assert a is not None and a < BOUND and a == normalize(q)
        assert normalize(turn(p)) == BOUND
        counts["boundary"] += 1


def special():
    assert BOUND == encode(XI) and normalize(LIMIT) is None
    for p in (LIMIT, parse("00 11 22"), parse("00 11 20 33 21")):
        assert normalize(p) is None
    x = PI
    for _ in range(9):
        a = encode(x)
        assert standard(a) and normalize(a) == a and a < LIMIT
        v = x
        for j in range(1, 6):
            prev = v
            v = approach(v, j)
            assert v < prev and sup(v, j) == prev
            counts["nested"] += 1
        x = epsilon(x)
    for p, ans in (
        ("00 11 20 30 20 02 55 50", "00 11 20 33 30"),
        ("00 10 11 20 11 52 40", "00 11 20 30 40"),
        ("00 11 20 02 44 33", "00 11 20 33"),
    ):
        x = parse(p)
        for _ in range(3):
            assert normalize(x) == parse(ans)
            x = turn(x)
            counts["special"] += 1
    # The second expansion used to repeatedly unseal the same interval.
    long_case = expand(parse("00 01 11 02 03 30 20 01 13 50"), 2)
    assert projection(long_case, {1, 2, 5, 8, 10, 13}) == parse("00 11 20" + " 30" * 9)
    boundary_cases()
    print(counts, flush=True)


def reference(p, m, b, expected):
    a = projection(p, m, b)
    assert a == (expected if expected < LIMIT else None), (p, m, b, a, expected)
    counts["reference", a is None] += 1


def profile(res, values, levels):
    if any(x is None for x in res):
        assert all(x is None for x in res)
        return "top"
    if res[0] == res[-1]:
        return "same"
    z = [levels(x) for x in res]
    if all(a >= b for a, b in zip(z, values)):
        return "strong"
    assert all(a >= b for a, b in zip(res, values))
    if z[-1] == z[0]:
        return "masked"
    assert z[-1] >= strict(values[-1])
    a = left_difference(strict(values[-1]), z[-1])
    assert a <= z[0] and all(t == max(z[0], add(strict(b), a)) for t, b in zip(z, values)), (
        levels.__name__,
        show(a),
        list(map(show, z)),
        list(map(show, values)),
        list(map(show, res)),
    )
    return "weak"


def levels(x):
    if x and x == lead(x) and x[0][0].kind == 1:
        return read(x[0][0].index)
    return strict(x)


def profiles(total):
    r = Random(442105)
    c = PI
    stages = [ONE, add(ONE, ONE), add(OMEGA, ONE), add(omega(OMEGA), ONE)]
    for i in range(5):
        stages.append(add(c, ONE))
        c = epsilon(c)
    Q = Counter()
    for i in range(total):
        n = r.randrange(3, 10)
        p = [(0, 0)]
        for k in range(2, n):
            p.append((r.choice([0, 1, r.randrange(k), k - 1]), r.choice([0, 0, 1, r.randrange(k)])))
        p = tuple(p) + ((r.randrange(1, n), 0),)
        m = frozenset(j for j, (f, g) in enumerate(p, 1) if f == 0 and r.randrange(2)) or FIRST
        b = r.randrange(n) if r.randrange(2) else 0
        try:
            vals = [series(p, (ONE,) * (n - 1) + (y,), m, active, 1, b) for y in stages]
            for f in (strict, levels):
                Q[profile(vals, stages, f)] += 1
            if i % 3 == 0:
                vals = [root(p, (ONE,) * (n - 1) + (y,)) for y in stages]
                assert all(x is None for x in vals) or all(x is not None for x in vals)
                if vals[0] and vals[-1].shift != vals[0].shift:
                    assert all(x.shift >= y for x, y in zip(vals, stages))
                    Q["shift"] += 1
        except Exception:
            print(i, fmt(p), m, b, Q)
            raise
    print(Q, flush=True)


def weighted(total):
    """Replace a terminal weight or an initial value by actual physical columns."""
    r = Random(321452)
    Q = Counter()
    sizes = [OMEGA, PI, add(PI, ONE), XI, add(XI, ONE), epsilon(XI)]
    for i in range(total):
        n = r.randrange(4, 9)
        p = [(0, 0), r.choice([(1, 1), (1, 0), (0, 1), (0, 0)])]
        for k in range(3, n):
            p.append((r.choice([0, 1, r.randrange(k), k - 1]), r.choice([0, 0, 1, r.randrange(k)])))
        a = r.randrange(1, n)
        p = tuple(p) + ((a, 0),)
        k = r.choice(sizes)
        init = encode(k)
        q = p[:-1] + tuple((f + n - 1 if f else a, g + n - 1 if g else 0) for f, g in init)
        z = root(p, (ONE,) * (n - 1) + (k,))
        v = root(q, (ONE,) * len(q))
        assert (z and z[:2]) == (v and v[:2]), (p, fmt(q), z, v)
        Q["weight"] += 1
        z = root(p, (ONE,) * n)
        if z:
            q = init + tuple(tuple(j + len(init) - 1 if j > 1 else j for j in col) for col in p[1:])
            v = root(q, (ONE,) * len(q))
            # All init colours collapse to its first colour for these epsilon seeds.
            if k == lead(k) and k >= PI:
                assert all(f for f, g in init[1:])
                assert v and strict(v.value) == max(strict(z.value), add(strict(k), z.shift)), (
                    p,
                    fmt(q),
                    v,
                    z,
                )
                Q["seed"] += 1
        if i % 5 == 1:
            s = add(approach(k, 1), ONE)
            v = root(p, (ONE,) * (n - 1) + (s,), 2)
            if v:
                for j in (n + 4, n + 5):
                    x = root(p, (ONE,) * (n - 1) + (evaluate(s, {1: j}),))
                    assert x and evaluate(v.value, {1: j}) == x.value
                    Q["sym"] += 1
    print(Q, flush=True)


def six():
    import free_solver
    import free_projection

    S = Counter()
    new = set()
    with patch.object(free_solver, "free_cutoff", old), patch.object(free_projection, "free_cutoff", old):
        for i, p in enumerate(tables(2, 6)):
            y = normalize(p)
            z0 = old.normalize(p)
            assert z0 == (y if y is not None and y < BOUND else None), (fmt(p), y, z0)
            S["old" if z0 is not None else "new" if y is not None else "big"] += 1
            if i % 50000 == 0:
                print(i, S, flush=True)
            if z0 is not None or (y is None and i % 29):
                continue
            a = free_solver.normalize(p, budget=0)
            if a:
                if y is not None:
                    assert y == a.answer, (fmt(p), fmt(y), fmt(a.answer), a.proof[:2])
                else:
                    assert a.answer >= LIMIT, (fmt(p), fmt(a.answer))
                S["cross" if y else "bigcross"] += 1
            elif y:
                a = free_solver.normalize(p, budget=1)
                if a:
                    assert y == a.answer
                    S["one"] += 1
                else:
                    assert y == BOUND and p in SIX
                    new.add(p)
    assert new == set(SIX)
    boundary_cases()
    print(S, len(new))


if __name__ == "__main__":
    full = "--full" in argv
    if "--width6" in argv:
        six()
    else:
        special()
        earlier(full, reference)
        print(counts, flush=True)
        profiles(30000 if full else 300)
        weighted(8000 if full else 100)
        random_trials(60000 if full else 300, reader=z, previous=old, cap=LIMIT, seed=528329)
