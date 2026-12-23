"""Checks for the two-row cutoff epsilon_(omega^(omega*2))."""

from collections import Counter
from random import Random
from sys import argv
import free_cnf as cnf
from check_free_finite import physical
from check_free_polynomial import earlier
from free_bms import parse, fmt, turn, expand, marked
from free_blocks import packet_cost, series
from free_decide import opened
from free_double import active, projection, root, normalize, NU, CAP, LIMIT, TEST, unseal
from free_finite import feedback
from free_frontier import earliest
from free_omega_towers import (
    ONE,
    OMEGA,
    Index,
    epsilon,
    encode,
    decode,
    evaluate,
    approach,
    sup,
    add,
    mul_power,
    omega,
    log,
    natural,
)
from free_polynomial import projection as smaller
from marked_fast import solve
from parents import standard

LARGE = encode(LIMIT)
SMALL = parse("00 11 20 30")
CASES = ("00 11 00 02 44 23", "00 11 20 02 44 23", "00 11 20 02 44 30")
counts = Counter()
rng = Random(825421)


def known(p, m, b, expected):
    z = projection(p, m, b)
    assert z == (expected if expected < LARGE else None), (p, m, b, z, expected)
    counts["reference", z is None] += 1


def special():
    assert LARGE == parse("00 11 20 30 20 50")
    for s in CASES:
        p = parse(s)
        assert normalize(p) == SMALL
        old = ()
        for k in range(6):
            z = normalize(expand(p, k))
            assert z is not None and old < z < SMALL, (p, k, z)
            old = z
            counts["child"] += 1
        for _ in range(3):
            p = turn(p)
            assert normalize(p) == SMALL
    for j in range(6):
        for k in range(1, 4):
            h = cnf.add(cnf.OMEGA, natural(j))
            b = ((h, (0, (k,))),)
            for tail in (cnf.ZERO, cnf.ONE, cnf.OMEGA, cnf.omega(natural(3))):
                x = epsilon(Index(value=cnf.add(b, tail)))
                a = encode(x)
                assert a < LARGE and standard(a) and decode(a) == x
                assert normalize(a) == a
                for t in range(1, 8):
                    y = approach(x, t)
                    assert y < x and sup(y, t) == x, (j, k, t, x, y)
                    assert omega(log(y)) == y and log(omega(y)) == y
                    if t < 5:
                        vals = {i: i + 4 for i in range(1, t + 1)}
                        assert evaluate(y, vals) == evaluate(approach(evaluate(x, vals), t), vals)
                    counts["limit"] += 1
                    x = y
    assert normalize(LARGE) is None and normalize(parse("00 11 20 30 30")) is None
    # Repetitions with a cofinal natural factor in a degree.
    for m in range(4):
        p = parse("00 11") + ((2, 0),) * (m + 1)
        v = add(approach(OMEGA, 1), ONE)
        for z in (v, add(OMEGA, v)):
            w = (ONE,) * (len(p) - 1) + (z,)
            y = root(p, w, ONE, 2)
            for k in range(1, 6):
                q, s, _ = physical(p, tuple(evaluate(a, {1: k}) for a in w), {1}, 0)
                assert encode(evaluate(y, {1: k})) == projection(q, s) == solve(q).answer
                counts["cofinal"] += 1
            assert sup(y, 1) == (epsilon(Index(value=NU)) if z < OMEGA else LIMIT)


def random_check(p, m, b, j):
    n = len(p)
    z = projection(p, m, b)
    if z:
        assert standard(z) and z < LARGE and encode(decode(z)) == z
        counts["extended"] += int(z >= SMALL)
    if not j % 4:
        a = smaller(p, m, b)
        assert a == (z if z is not None and z < SMALL else None)
        counts["prior"] += 1
    if marked(p):
        v = solve(p).answer
        assert normalize(p) == (v if v < LARGE else None)
        counts["marked"] += 1
    if not j % 5:
        x = epsilon(Index(value=cnf.add(NU, natural(j % 3))))
        a = encode(x)
        q = a + tuple(tuple(i + len(a) - 1 if i > 1 else i for i in c) for c in p[1:])
        y = root(p, (ONE,) * n, x)
        assert projection(q, {1}) == (encode(y) if y is not None else None)
        counts["seed"] += 1
    if not j % 3:
        vac = [i for i, (_, g) in enumerate(p, 1) if not g and not any(i in c for c in p)]
        if vac:
            d = epsilon(Index(value=NU))
            w = [ONE] * n
            for i in rng.sample(vac, min(len(vac), 2)):
                w[i - 1] = rng.choice((OMEGA, add(ONE, ONE), add(OMEGA, ONE), TEST, d, add(d, ONE)))
            w = tuple(w)
            q, s, k = physical(p, w, m, b)
            v = series(p, w, m, active, 1, b)
            assert projection(q, s, k) == (encode(v) if v is not None else None), (w, q, s, k, v)
            counts["weight"] += 1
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
    if (g or f) > 1 and feedback(p):
        base = opened(p)
        i, r = earliest(base.table, len(base.table) - 1)
        if r == 2:
            v, u = unseal(p, (ONE,) * len(p), i + 1)
            assert root(v, u) == root(p, (ONE,) * n)
            counts["box"] += 1
        elif (f, g) != (i + 1, 0):
            d = epsilon(Index(value=NU))
            c = packet_cost(p, (ONE,) * n, d, active, 1)
            assert c is None or c >= mul_power(d, OMEGA)
            counts["bound"] += 1


def randoms(size):
    for j in range(size):
        n = rng.randint(4, 10)
        p = tuple(
            tuple(rng.randrange(i) if rng.randrange(4) else 0 for _ in range(2))
            for i in range(1, n + 1)
        )
        m = frozenset(
            i for i, (f, _) in enumerate(p, 1) if not f and rng.randrange(2)
        ) or frozenset({1})
        b = rng.randrange(n) if j % 2 else 0
        try:
            random_check(p, m, b, j)
        except Exception:
            print("failure", j, fmt(p), m, b, flush=True)
            raise
        if j % 4000 == 3999:
            print(j + 1, counts, flush=True)


if __name__ == "__main__":
    full = "--full" in argv
    special()
    earlier(full, known)
    print(counts, flush=True)
    randoms(20000 if full else 500)
    print("OK", counts)
