"""Check both initial weights of the local fan, including actual large openings."""

from collections import Counter
from random import Random
from unittest.mock import patch
import sys

from arithmetic import next_epsilon
from check_free_open import actual
from free_bms import parse, tables, fmt, expand, validate
from free_fan import o
from free_fan_cut import solve, analyze, index
from free_open import E
from free_open_high import lift, specialize
from free_port import phi
from free_solver import read_prefix
from free_stable import BASE
from parents import standard


def reduce(p, s):
    def shift(x):
        return x - s + 2 if x >= s else x

    return ((0, 0),) + tuple((shift(a), shift(b)) for a, b in p[s - 1 :])


def check(p, d, deep):
    c = analyze(p)
    if not c:
        return
    d["local"] += 1
    if not (m := index(p)):
        return
    d["through"] += 1
    a = solve(p, read_prefix)
    if not a:
        return
    cold = not c.local[0][1]
    d["hit"] += 1
    d["cold"] += cold
    d["not-root"] += not c.root
    d["prefix"] += c.s > 2
    assert standard(a.n) and standard(a.x)
    if old := read_prefix(p):
        assert old[0] == a.n, (fmt(p), fmt(old[0]), fmt(a.n))
        d["rank"] += 1
        d["cold-rank"] += cold
        if old[1]:
            assert old[1] == a.x, (fmt(p), fmt(old[1]), fmt(a.x))
            d["red"] += 1
    if not deep:
        return
    z = reduce(p, c.s)
    assert index(z) == m
    b = o.read_standard(BASE)
    for v in (BASE, o.encode(phi(b[0].body, b))) if cold else (E, next_epsilon(E), BASE):
        y = c.opened(v)
        r = o.read_standard(v)
        assert y and lift(o.read_standard(y), r) == m
        assert specialize(m, r) == o.read_standard(y)
        d["base"] += 1
        q = actual(z, v)
        if len(q) <= 13 and (u := read_prefix(q)):
            assert u[0] == y and (not u[1] or u[1] == y), (fmt(p), fmt(q), u, fmt(y))
            d["opened"] += 1
            d["cold-open"] += cold
        for k in (0, 1, 2):
            t = expand(q, k)
            assert t == actual(expand(z, k), v)
            if len(t) <= 11 and (u := read_prefix(t)):
                assert u[0] < y, (p, t, u, y)
                d["opened-term"] += 1
    for k in range(3):
        t = expand(p, k)
        if len(t) <= 13 and (u := read_prefix(t)):
            assert u[0] < a.n and (not u[1] or u[1] <= a.x), (p, t, u, a)
            d["term"] += 1


def make(r):
    s = r.randrange(2, 5)
    b = s + 1
    n = r.randrange(b + 2, b + 7)
    cold = r.randrange(2) == 0
    p = [(r.randrange(i), r.randrange(i)) for i in range(1, s)]
    p.append((r.randrange(2), 1 if cold else r.randrange(2)))
    p.append((r.choice([s, s, 0, 1]), 0 if cold else 1))
    for i in range(b + 1, n):
        p.append((r.choice([0, 1, b, *range(s, i)]), r.choice([0, 0 if cold else 1, b, b])))
    j = r.randrange(s, n)
    p[j - 1] = (1, p[j - 1][1])
    k = r.choice([i for i in range(b, n) if i != j])
    p[k - 1] = (s, p[k - 1][1])
    p.append((r.randrange(b + 1, n), s))
    validate(tuple(p))
    return tuple(p)


def main(full):
    d = Counter()
    for n in range(4, 7 if full else 6):
        for q in tables(2, n - 1):
            for s in range(2, n - 1):
                for a in range(s + 1, n):
                    p = q + ((a, s),)
                    check(p, d, n <= 5 or any(g > 2 for f, g in q))
        print(n, d, flush=True)
    for raw in (
        "00 00 21 33 13 42",
        "00 01 21 33 13 42",
        "00 10 01 20 33 42",
        "00 10 01 20 33 52",
        "00 10 01 33 20 42",
        "00 01 10 23 33 42",
        "00 01 20 33 13 42",
    ):
        p = parse(raw)
        check(p, d, True)
        a = solve(p, read_prefix)
        assert a.x == a.n == parse("00 11 22 32")
    r = Random(77852)
    for i in range(6000 if full else 200):
        p = make(r)
        check(p, d, i % 12 == 0 and len(p) <= 9)
        if i % 1500 == 1499:
            print(i + 1, d, flush=True)
    print("OK", d)


if __name__ == "__main__":
    with patch("free_fan_cut.solve", return_value=None):
        main("--full" in sys.argv)
