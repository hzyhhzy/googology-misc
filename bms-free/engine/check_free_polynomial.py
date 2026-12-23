"""Independent small data, symbolic limit arithmetic and actual copies."""

from collections import Counter
from pathlib import Path
from random import Random
from sys import argv
import json

from check_free_finite import physical
from free_bms import parse, fmt, turn
from free_blocks import projection as smaller
from free_frontier import diff
from free_polynomial import projection, active, series, root, normalize
from free_omega_towers import (
    BASE,
    ONE,
    OMEGA,
    add,
    epsilon,
    omega,
    log,
    strict_index,
    approach,
    sup,
    evaluate,
    encode,
    decode,
)
from free_projection import projection as old
from free_epsilon import iterate
from parents import standard

LIMIT = parse("00 11 20 30")
SMALL = parse("00 11 20 20")
rng = Random(854340)
counts = Counter()


def compare(p, m, b, expected):
    z = projection(p, m, b)
    assert z == (expected if expected < LIMIT else None), (fmt(p), m, b, z, expected)
    counts["reference", z is None] += 1


def earlier(full, check=compare):
    data = json.loads(Path(__file__).with_name("free-2x5.json").read_text(encoding="utf8"))
    for j, (key, (z, _)) in enumerate(data.items()):
        if not full and j % 12:
            continue
        p = parse(key)
        low = frozenset(i for i, (f, _) in enumerate(p, 1) if not f)
        check(p, low, 0, parse(z))
        for i in low:
            m = frozenset({i})
            a = old(p, m, complete_small=False)
            if a is None:
                continue
            check(p, m, 0, a)
            u = old(p[:-1], m - {len(p)}, complete_small=False)
            if u is not None:
                check(p, m, len(p) - 1, diff(u, a))
    if check is compare:
        print(counts, flush=True)


def polynomials():
    for j in range(9):
        expected = iterate(parse("00 11"), ((0, 0),) + ((1, 0),) * j)
        i = BASE.move(1, j)
        for k in reversed(range(j + 1)):
            if j > 0 and k:
                expected = iterate(expected, ((0, 0),) + ((1, 0),) * k)
                i = i.move(1, k)
            for extra in (0, 1, 3):
                x = epsilon(i.move(extra))
                a = iterate(expected, ((0, 0),) * extra)
                assert encode(x) == a and decode(a) == x and standard(a)
                assert normalize(a) == a
                for t in range(1, 12):
                    y = approach(x, t)
                    assert y < x and sup(y, t) == x, (t, x, y, sup(y, t))
                    assert omega(log(y)) == y and log(omega(y)) == y
                    assert strict_index(y) <= strict_index(x)
                    if t < 5:
                        vals = {k: 3 + k for k in range(1, t + 1)}
                        assert evaluate(y, vals) == evaluate(approach(evaluate(x, vals), t), vals)
                    x = y
                    counts["limit"] += 1
    for k in range(10):
        a = parse("00 10 12 33 20 31") + ((2, 0),) * k
        assert normalize(a) == encode(epsilon(BASE.move(1, k + 1)))
    assert normalize(LIMIT) is None
    assert normalize(parse("00 11 21")) is None


def weight(p, m, b):
    vac = [i for i, (_, g) in enumerate(p, 1) if not g and not any(i in c for c in p)]
    if not vac:
        return
    w = [ONE] * len(p)
    for i in rng.sample(vac, min(2, len(vac))):
        z = epsilon(BASE.move(1, rng.randrange(2, 6)).move(rng.randrange(1, 3)))
        w[i - 1] = rng.choice((add(z, ONE), z, add(OMEGA, ONE), OMEGA))
    w = tuple(w)
    q, s, k = physical(p, w, m, b)
    if len(q) > 22:
        return
    y = series(p, w, m, active, 1, b)
    v = projection(q, s, k)
    assert v == (encode(y) if y is not None else None), (p, m, b, w, q, v, y)
    counts["physical"] += 1


def random_case(p, m, b, j):
    n = len(p)
    z = projection(p, m, b)
    if z:
        assert z < LIMIT and standard(z) and encode(decode(z)) == z
        counts["large exact"] += int(z >= SMALL)
    if j % 3 == 1:
        a = smaller(p, m, b)
        assert (z if z is not None and z < SMALL else None) == a, (p, m, b, z, a)
        counts["smaller"] += 1
    if j % 4 == 0:
        weight(p, m, b)
    if j % 5 == 2:
        x = epsilon(BASE.move(1, rng.randint(2, 5)))
        # A one-colour root of length x. Subsequent external addresses
        # that used to reference the first column still point to it.
        a = encode(x)
        u = a + tuple(tuple(v if v <= 1 else v + len(a) - 1 for v in c) for c in p[1:])
        y = root(p, (ONE,) * n, x)
        v = projection(u, {1})
        assert v == (encode(y) if y is not None else None), (p, u, y, v)
        counts["seed"] += 1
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


def randoms(num):
    for j in range(num):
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
            random_case(p, m, b, j)
        except Exception:
            print("failure", j, fmt(p), m, b, flush=True)
            raise
        if j % 4000 == 3999:
            print(j + 1, counts, flush=True)


if __name__ == "__main__":
    full = "--full" in argv
    polynomials()
    earlier(full)
    randoms(20000 if full else 600)
    print("OK", counts)
