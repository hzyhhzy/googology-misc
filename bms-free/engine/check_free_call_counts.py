"""Two-row cutoff epsilon_(omega^(omega^omega)), including repeated independent parts."""

from sys import argv
from random import Random
from collections import Counter
import free_second_cut as d
from free_call_counts import (
    parse,
    fmt,
    projection,
    normalize,
    active,
    series,
    root,
    TEST,
    cnf,
    LARGE,
    LIMIT,
    omega,
    add,
    ONE,
    OMEGA,
    Index,
    epsilon,
    encode,
    show,
)
from free_bms import expand, turn, marked
from free_omega_towers import evaluate, approach, sup, decode, natural
from check_free_finite import physical
from check_free_polynomial import earlier
from marked_fast import solve
from parents import standard


def reference(p, m, b, expected):
    ans = projection(p, m, b)
    assert ans == (expected if expected < encode(LIMIT) else None), (p, m, b, ans, expected)
    counts["reference", ans is None] += 1


def special():
    assert encode(LIMIT) == parse("00 11 20 30 40")
    assert normalize(encode(LIMIT)) is None
    for k in range(1, 5):
        a = parse("00 11 20") + ((3, 0),) * k
        b = len(a) + 1
        for c in range(2):
            for j in range(1, 4):
                for t in range(1, 4):
                    p = a + ((2, 0), (c, 2), (1, 1)) + ((b + 1, 0),) * j + ((b, 0),) * t

                    def power(n):
                        return cnf.omega(natural(n))

                    e = (
                        cnf.add(power(k), power(t + j))
                        if c
                        else max(cnf.add(power(k), power(t)), power(t + j))
                    )
                    target = epsilon(Index(value=cnf.omega(e)))
                    assert root(p, (ONE,) * len(p)) == target, (k, c, j, t, fmt(p))
                    assert normalize(p) == encode(target)
                    counts["paired"] += 1
    for p0, ans in (
        ("00 11 20 30 20 02 60 50", "00 11 20 30 20 50"),
        ("00 11 20 30 20 12 60 50", "00 11 20 30 30"),
        ("00 11 20 30 20 12 16 50", "00 11 20 30 30"),
        ("00 11 20 30 20 02 55 50", None),
        ("00 11 20 10 42 30", None),
    ):
        p = parse(p0)
        target = parse(ans) if ans else None
        if target:
            old = ()
            for i in range(4):
                y = normalize(expand(p, i))
                assert y is not None and old < y < target, (p0, i, old, y)
                old = y
                counts["children"] += 1
        for i in range(3):
            assert normalize(p) == target, fmt(p)
            counts["variants"] += 1
            p = turn(p)
    for i in range(1, 5):
        for j in range(3):
            deg = cnf.add(cnf.omega(natural(i + 1)), natural(j))
            for k in (1, 2):
                for tail in (cnf.ZERO, cnf.ONE, cnf.OMEGA, d.CAP):
                    y = epsilon(Index(value=cnf.add(((deg, (0, (k,))),), tail)))
                    a = encode(y)
                    assert standard(a) and a < encode(LIMIT) and decode(a) == y
                    assert normalize(a) == a
                    for t in range(1, 7):
                        x = approach(y, t)
                        assert x < y and sup(x, t) == y
                        vals = {s: s + 4 for s in range(1, t + 1)}
                        assert evaluate(x, vals) == evaluate(approach(evaluate(y, vals), t), vals)
                        counts["limits"] += 1
                        y = x
    for m in range(3):
        p = parse("00 11") + ((2, 0),) * (m + 1)
        for a in (OMEGA, add(OMEGA, OMEGA), LARGE):
            v = add(approach(a, 1), ONE)
            w = (ONE,) * (len(p) - 1) + (v,)
            y = root(p, w, ONE, 2)
            for k in range(1, 6):
                q, marks, _ = physical(p, tuple(evaluate(e, {1: k}) for e in w), {1}, 0)
                assert encode(evaluate(y, {1: k})) == projection(q, marks) == solve(q).answer
                counts["variable weight"] += 1
            assert sup(y, 1) == epsilon(Index(value=cnf.omega(cnf.decode(encode(a)))))


r = Random(844155)
counts = Counter()


def test(p, j):
    n = len(p)
    m = frozenset(i for i, (f, g) in enumerate(p, 1) if not f and r.randrange(2)) or frozenset({1})
    b = r.randrange(n) if r.randrange(2) else 0
    z = projection(p, m, b)
    if z is not None:
        assert standard(z) and z < encode(LIMIT)
        counts["ext"] += z >= encode(d.LIMIT)
    if j % 3 == 0:
        y = d.projection(p, m, b)
        assert y == (z if z is not None and z < encode(d.LIMIT) else None), (p, m, b, y, z)
        counts["old"] += 1
    if j % 5 == 0:
        seed = epsilon(
            Index(value=cnf.add(cnf.omega(cnf.add(cnf.OMEGA, cnf.OMEGA)), natural(r.randrange(3))))
        )
        a = encode(seed)
        q = a + tuple(tuple(i + len(a) - 1 if i > 1 else i for i in c) for c in p[1:])
        x = root(p, (ONE,) * n, seed)
        assert projection(q, {1}) == (encode(x) if x is not None else None)
        counts["seed"] += 1
    if j % 4 == 1:
        vac = [i for i, (_, g) in enumerate(p, 1) if not g and not any(i in c for c in p)]
        if vac:
            w = [ONE] * n
            for i in r.sample(vac, min(len(vac), 2)):
                w[i - 1] = r.choice(
                    (OMEGA, add(ONE, ONE), add(OMEGA, OMEGA), TEST, LARGE, add(OMEGA, ONE))
                )
            w = tuple(w)
            q, s, k = physical(p, w, m, b)
            v = series(p, w, m, active, 1, b)
            assert projection(q, s, k) == (encode(v) if v is not None else None), (w, q, s, k, v)
            counts["weight"] += 1
    if marked(p):
        v = solve(p).answer
        assert normalize(p) == (v if v < encode(LIMIT) else None)
        counts["marked"] += 1
    if not any(p[-1]):
        return
    f, g = p[-1]
    a = g or f
    q = turn(p)
    marks = m | {i + n - a for i in m if a < i < n or i == a and not g}
    if n in m:
        marks |= {len(q)}
    v = projection(q, marks, b)
    assert v == z, (p, m, b, q, marks, v, z)
    counts["turn"] += 1
    if j % 3 == 1:
        x = root(p, (ONE,) * n)
        if (f, g) == (1, 0):
            # At a low cut to the root the second physical root inherits its colour.
            y = series(q, (ONE,) * len(q), frozenset({1, n}), active)
        else:
            y = root(q, (ONE,) * len(q))
        assert x == y, (p, q, show(x) if x else "*", show(y) if y else "*")
        counts["root"] += 1


if __name__ == "__main__":
    full = "--full" in argv
    special()
    earlier(full, reference)
    print(counts, flush=True)
    for j in range(40000 if full else 500):
        n = r.randrange(4, 11)
        if j % 2:
            p = tuple(
                tuple(r.randrange(i) if r.randrange(4) else 0 for _ in range(2))
                for i in range(1, n + 1)
            )
        else:
            a = 2
            b = r.randrange(3, n)
            p = [(0, 0), r.choice(((1, 1), (0, 1), (1, 0), (0, 0)))]
            for i in range(3, n):
                q = list(range(i)) if i <= b else [0, 1, 2, *range(b, i)]
                if i == b:
                    q = [0, 1, 2]
                p.append((r.choice(q), r.choice(q)))
            p[r.randrange(b - 1, n - 1)] = (2, 0)
            p = tuple(p) + ((b, 0),)
        try:
            test(p, j)
        except Exception:
            print("failure", j, fmt(p), flush=True)
            raise
        if j % 2000 == 1999:
            print(j, counts, flush=True)
    print("OK", counts)
