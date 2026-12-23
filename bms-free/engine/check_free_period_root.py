"""Check the cofinal prefix rule against direct ordinal calculations on its cuts."""

from collections import Counter
from random import Random
import sys
from unittest.mock import patch

from free_bms import tables, expand, parse, fmt, validate, marked
from free_fan import o
from free_period_root import certificate, lift
from free_root_bound import B, complete, count, lower
from free_solver import normalize, simple_red
from free_twin import boundary, solve, weight


def reduce(p, s):
    def down(i):
        return i if i < s else i - s + 2

    return ((0, 0),) + tuple((down(f), down(g)) for f, g in p[s - 1 :])


def check(p, stats, deep):
    v = certificate(p)
    if not v:
        return
    stats["certified"] += 1
    s, b, j, end = v
    a, u = p[-1]
    w = len(p) - u
    q = lift(p, s)
    stats["changed"] += p != q
    stats["prefix"] += s > 2
    stats["gap"] += b > s + 1
    stats["moving"] += a >= u
    stats["later"] += j > 1
    stats["unmarked"] += not marked(q)
    stats["partial"] += end < len(p) - 1 + j * w
    b = b - s + 2
    for k in (j + 1, j + 2, j + 4, j + 10):
        h = end + (k - j) * w
        frame = expand(p, k)[:h]
        assert frame == expand(p, k + 1)[:h]
        assert lift(frame, s) == expand(q, k)[:h]
        z = reduce(frame, s)
        stats["copies"] += 1
        stats["replayed"] += z[-1][1] != b
        if k > j + 2 or len(z) > 16 or not deep:
            continue
        assert boundary(z, b) == (len(z), False), (p, v, k, z, b, boundary(z, b))
        t = lower(z, b)
        up = complete(z)
        assert t and t.delta == count(up, b) == count(z, b), (p, v, z, t)
        val = weight(up, b)
        assert len(val) == 1 and B(val) == t.delta, (p, v, z, t, val)
        stats["exact"] += 1
        if len(z) <= 10 and (m := normalize(z, budget=0)):
            y = solve(up, b)
            assert m.answer == y.n == y.x
            stats["cuts"] += 1
    if not deep or len(p) > 10 or p == q:
        return
    old = normalize(p, budget=0)
    new = normalize(q, budget=0)
    if old and new:
        assert old.answer == new.answer, (p, q, old, new)
        stats["rank"] += 1
        r = simple_red(p, old.answer)
        t = simple_red(q, new.answer)
        if r and t:
            assert r == t and (s > 2 or r == old.answer), (p, q, r, t)
            stats["red"] += 1
    if new:
        for k in (0, 1, 2):
            z = expand(p, k)
            if len(z) <= 10 and (m := normalize(z, budget=0)):
                assert m.answer < new.answer, (p, z, m, new)
                stats["term"] += 1


def make(r):
    s = r.randrange(2, 6)
    b = s + r.randrange(1, 4)
    u = b + r.randrange(1, 4)
    n = u + r.randrange(1, 5)
    p = [(r.randrange(i), r.randrange(i)) for i in range(1, s)]
    p.append((r.randrange(2), r.randrange(2)))
    for i in range(s + 1, n):
        lows = [0, 1, *range(s, i)]
        highs = [0, 1, s] + ([b] if i > b else [])
        f, g = r.choice(lows), r.choice(highs)
        if i == b:
            f, g = r.choice([s, s, f]), r.choice([g, s, s])
        elif i >= u and r.randrange(2):
            f, g = r.choice([b, *range(b, i)]), r.choice([g, b])
        p.append((f, g))
    p.append((r.choice([u, n - 1, 0, 1, b, *range(s, n)]), u))
    validate(tuple(p))
    return tuple(p)


def main(full):
    stats = Counter()
    for n in range(5, 7 if full else 6):
        for p in tables(2, n):
            if p[-1][1] > 3:
                check(p, stats, True)
        print(n, stats, flush=True)
    for text in (
        "00 10 01 22 33 44",
        "00 11 12 20 33 44",
        "00 10 12 21 33 55",
        "00 00 11 33 44 50 65",
        "00 01 10 32 04 55 65 57",
    ):
        p = parse(text)
        validate(p)
        check(p, stats, True)
    r = Random(78954)
    for i in range(12000 if full else 400):
        p = make(r)
        check(p, stats, i % 8 == 0 or len(p) <= 8)
        stats["random"] += 1
        if i % 3000 == 2999:
            print(i + 1, stats, flush=True)
    print("OK", stats)


if __name__ == "__main__":
    with patch("free_period_root.certificate", return_value=None):
        main("--full" in sys.argv)
