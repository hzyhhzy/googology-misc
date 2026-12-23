"""Independent checks for a second high target at a fan limit."""

from collections import Counter
from random import Random
from unittest.mock import patch
import sys

from free_bms import tables, validate, expand, fmt
import free_open
import free_dual
import free_flat_limit as limit
from free_solver import normalize
from free_lift import solve as fan_limit
from free_stable import total
from parents import standard, diagonal
from arithmetic import times


compute = limit.solve


def direct(p, q):
    return len(p) == len(q) and all(not a or a == b for x, y in zip(p, q) for a, b in zip(x, y))


def start(a):
    z = free_dual.state(a)
    assert z
    return z.n, z.x


def check(p, v, d, solve=True, terms=3):
    b = v.root
    q = limit.lower(p)
    r = v.upper(p)
    validate(q)
    validate(r)
    assert direct(q, p) and direct(p, r)
    u = p[-1][1]
    tail = ((0, 0),) + tuple(
        (f - u + 2 if f >= u else f, g - u + 2 if g >= u else g) for f, g in q[u - 1 :]
    )
    l = fan_limit(tail)
    assert l and l.n == l.x == diagonal(2, 3)
    np, xp = start(p[: b - 1])
    n, x = compute(p, start)
    assert n == times(np, x) and standard(n) and standard(x)
    assert x > xp
    d["bounds"] += 1
    d["many"] += len(v.blocks) > 1
    d["prefix"] += b > 2
    d["prefix-n>x"] += np > xp
    if solve and (t := normalize(p, budget=0)):
        assert n == t.answer, (fmt(p), v, fmt(n), t)
        d["independent"] += 1
    prev = None
    surface = None
    for k in range(terms):
        m, y, z = (expand(w, k) for w in (q, p, r))
        assert direct(m, y) and direct(y, z)
        c = free_open.sector(z, b)
        assert c and free_open.inactive(c), (p, v, k, z)
        for a, h in v.blocks:
            for i in range(k + 1 if a > u else 1):
                s = a + i * (len(p) - u)
                t = h + i * (len(p) - u)
                assert all(f == 1 or f >= s for f, g in z[s - 1 : t])
                assert not any(s < f <= t for f, g in z[t:])
                d["block"] += 1
        d["term"] += 1
        if not solve:
            continue
        v1 = free_open.solve(z, b, xp)
        assert v1 and (surface is None or surface < v1) and v1 < x, (p, v1, x)
        surface = v1
        cap = total(np, xp, v1)
        assert cap < n
        d["upper"] += 1
        if b == 2 and len(y) <= 12:
            v2 = free_dual.state(y)
            assert v2 and v2.n <= cap and v2.x <= v1 and (prev is None or prev < v2.n)
            prev = v2.n
            d["dual"] += 1
        if y == z:
            d["identical"] += 1


def generated(rng):
    b = rng.randint(2, 5)
    p = [(rng.randrange(j), rng.randrange(min(j, 3))) for j in range(1, b)]
    p.append((rng.randrange(2), rng.randrange(2)))

    def add(n):
        a = len(p) + 1
        for j in range(n):
            i = len(p) + 1
            p.append((rng.choice([0, 1] + list(range(a, i))), rng.choice([0, 1, b])))
        p.append((1, b))

    if rng.randrange(2):
        add(rng.randrange(3))
    u = len(p) + 1
    p.append((rng.choice([0, 1, b]), 1))
    add(rng.randrange(4))
    f = u
    for j in range(rng.randrange(3)):
        p.append((f, rng.randrange(2)))
        f = len(p)
        if rng.randrange(2):
            add(rng.randrange(3))
    p.append((f, u))
    return tuple(p)


def main(full):
    d = Counter()
    for i in range(3, 7 if full else 6):
        for p in tables(2, i):
            if v := limit.witness(p):
                check(p, v, d)
        print(i, d, flush=True)
    rng = Random(340121)
    for i in range(2500 if full else 200):
        p = generated(rng)
        v = limit.witness(p)
        assert v, (p, v)
        check(p, v, d, solve=i % 10 == 0 and len(p) <= 11, terms=rng.randint(1, 6))
        d["random"] += 1
    print("OK", d)


if __name__ == "__main__":
    with patch("free_flat_limit.solve", new=lambda *args: None):
        main("--full" in sys.argv)
