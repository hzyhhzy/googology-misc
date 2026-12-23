"""Check the arbitrary-height terminal transfer, with its solver entry disabled."""

from collections import Counter
from random import Random
import sys
from unittest.mock import patch

from arithmetic import times
from free_bms import expand, fmt, parse, tables, validate
from free_solver import read_prefix
from free_terminal_cut import cuts, solve
from parents import standard


def check(p, stats, deep):
    stats["input"] += 1
    if not (v := solve(p, read_prefix)):
        return
    n, x, s, kind = v
    t = next(t for i, t in cuts(p) if i == s)
    a = read_prefix(p[: s - 1])
    assert read_prefix(t) == (x, x) and times(a[0], x) == n
    assert standard(n) and standard(x) and x <= n
    stats["hits"] += 1
    stats[kind] += 1
    stats["long"] += s > 2
    stats["different"] += x != n
    stats["tall"] += len(p[0]) > 2
    if m := read_prefix(p):
        assert m[0] == n, (fmt(p), fmt(t), fmt(m[0]), fmt(n))
        stats["rank"] += 1
        if m[1]:
            assert m[1] == x, (p, t, m, x)
            stats["red"] += 1
    if not deep:
        return
    for q, y in ((p, n), (t, x)):
        for k in range(3):
            z = expand(q, k)
            if len(z) > 11:
                continue
            if r := read_prefix(z):
                assert r[0] < y, (p, q, k, z, y, r)
                stats["terms"] += 1
                if r[1]:
                    assert r[1] < x
                    stats["term-red"] += 1


def make(r):
    h = r.randrange(2, 6)
    s = r.randrange(2, 5)
    n = s + r.randrange(1, 5 if h < 4 else 4)
    p = [tuple(r.randrange(i) for _ in range(h)) for i in range(1, s)]
    for i in range(s, n):
        opt = [0, *range(s, i)]
        f = r.choice([1, *opt]) if i > s else r.randrange(2)
        u = tuple(r.choice(opt) if r.randrange(2) else 0 for _ in range(h - 1))
        p.append((f, *u))
    j = r.randrange(s - 1, n - 1)
    p[j] = (1, *p[j][1:])
    p.append((r.randrange(s, n), 1, *([0] * (h - 2))))
    validate(tuple(p))
    return tuple(p)


def main(full):
    stats = Counter()
    for h, n in ((2, 3), (2, 4), (2, 5), (3, 4), (4, 4), (2, 6)):
        if not full and (n > 5 or h > 3):
            continue
        for i, q in enumerate(tables(h, n - 1)):
            for a in range(2, n):
                check(q + ((a, 1, *([0] * (h - 2))),), stats, n <= 5 or i % 23 == 0)
        print(h, n, stats, flush=True)
    for raw, out in [
        ("00 00 12 20 33 41", "00 11 22 31"),
        ("00 10 02 22 33 41", "00 11 22 31"),
        ("00 01 22 10 41", "00 11 10 33"),
        ("000 000 222 100 410", "000 111 100 330"),
    ]:
        p = parse(raw)
        assert solve(p, read_prefix).n == parse(out)
        check(p, stats, True)
    # The inner root has already reached epsilon zero. The outer iteration
    # can stop there even though the inner terminal return reaches epsilon one.
    p = parse("00 00 22 10 21")
    assert solve(p, read_prefix) is None
    assert read_prefix(p) == (parse("00 11 10 33"), parse("00 11"))
    r = Random(6810)
    for i in range(4500 if full else 180):
        p = make(r)
        check(p, stats, i % 9 == 0)
        if i % 1000 == 999:
            print(i + 1, stats, flush=True)
    print("OK", stats)


if __name__ == "__main__":
    with patch("free_terminal_cut.solve", return_value=None):
        main("--full" in sys.argv)
