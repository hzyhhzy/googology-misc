"""Check individual D counts, dropped causes, ordinary ranks and the limit."""

from collections import Counter
from random import Random
from unittest.mock import patch
import sys

from arithmetic import exp_omega, times_power
from free_bms import expand, parse, tables, validate
from free_fan import o
from free_passive_series import opened, split, solve, ONE, OMEGA
from free_projection import projection
from free_solver import normalize, simple_red, marked_nf
from parents import standard


def check(p, d, deep):
    s = split(p)
    if not s:
        return
    d["candidate"] += 1
    v = solve(p)
    if not v:
        return
    t, a, b, e = s
    n, x, r, _ = v
    d["accepted"] += 1
    d["limit"] += e == OMEGA
    d["gap"] += b > a + 1
    d["extra"] += a > 2
    assert standard(n) and marked_nf(n) == n
    assert o.encode(o.omega(o.omega(o.mul(o.read_standard(r), o.read_standard(e))))) == n
    if not deep:
        return
    old = normalize(p, budget=0)
    if old:
        assert old.answer == n, (p, old, v)
        d["known"] += 1
        z = simple_red(p, n)
        if z:
            assert z == x, (p, z, x)
            d["red"] += 1
    h = ((0, b),)
    prev = ()
    for k in (1, 2, 3):
        if e == OMEGA:
            q = expand(p, k)
            assert q[: len(t)] == t and q[len(t) :] == h * (len(q) - len(t))
            m = solve(q)
            assert m and m.x == x and prev < m.n < n
            prev = m.n
            d["terms"] += 1
        w = opened(t + h * k, a, x, b, len(t) + k)
        mark = projection(w.p, w.signals)
        mult = times_power(r, ONE * k)
        if mark is not None:
            assert mark == mult, (p, k, w, mark, mult)
            d["signals"] += 1
        z = exp_omega(mult)
        u = opened(t + h * k, a, x, a, len(t) + k)
        if len(u.p) > 16:
            continue
        actual = projection(u.p, u.d)
        if actual is not None:
            assert actual == z, (p, k, u, actual, z)
            d["markers"] += 1
        if k <= 2:
            before = opened(t, a, x, a, b - 1)
            q = normalize(before.p, budget=0)
            if q and q.answer <= exp_omega(r):
                if fresh := normalize(u.p, budget=0):
                    assert fresh.answer == z, (p, k, u, fresh, z)
                    d["whole"] += 1


def sample(rng):
    a = rng.randrange(2, 5)
    p = [(rng.randrange(i), rng.randrange(i)) for i in range(1, a)]
    p.append((rng.randrange(2), 1))
    for i in range(a + 1, a + 1 + rng.randrange(3)):
        p.append((rng.choice([0, 1, a]), rng.choice([0, 1, a])))
    b = len(p) + 1
    p.append((rng.choice([0, 1, a]), 1))
    for _ in range(1 + rng.randrange(2)):
        p.append((0, a))
    for _ in range(rng.randrange(3)):
        p.append((rng.choice([0, b]), rng.choice([0, 1, b])))
    p.append((b, rng.choice([b, b, 0])))
    if p[-1][1] and rng.randrange(2):
        p.append((0, len(p)))
    else:
        p.extend([(0, b)] * rng.randrange(1, 4))
    validate(tuple(p))
    return tuple(p)


def main(full):
    d = Counter()
    p = parse("00 11 21 02 33 05")
    v = solve(p)
    assert v.x == parse("00 11 22") and v.width == parse("00 11 22 11")
    assert v.n == parse("00 11 22 11 10 55 66 55 50 99 10,10 99 90 13,0")
    check(p, d, True)
    assert d["whole"] == 2 and d["terms"] == 3
    print("main", d, flush=True)
    if full:
        for p in tables(2, 6):
            if not p[-1][0] and p[-1][1] >= 3:
                check(p, d, True)
        print(6, d, flush=True)
    rng = Random(590204)
    for i in range(1600 if full else 55):
        p = sample(rng)
        check(p, d, i % 12 == 0 or len(p) <= 7)
        d["random"] += 1
        if i % 400 == 399:
            print(i + 1, d, flush=True)
    print("OK", d)


if __name__ == "__main__":
    with patch("free_passive_series.solve", return_value=None):
        main("--full" in sys.argv)
