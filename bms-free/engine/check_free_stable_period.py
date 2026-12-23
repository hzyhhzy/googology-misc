"""Regression for the stable period bound. Includes a low scan with source tags."""

from collections import Counter
from random import Random
from sys import argv
from unittest.mock import patch

from free_bms import tables, expand, parse, fmt, validate, marked
from free_solver import normalize, read_prefix, marked_nf
from free_stable import solve as finite, BASE
from free_loose import fill
from free_stable_period import certificate, solve, SOURCE, D
from free_deferred import witness


def tagged(p, s):
    cells = {}
    for i, (f, g) in enumerate(p[s:], s + 1):
        assert g in (0, 1, s)
        carry = {f: g == 1} if f >= s else {}
        token = carry.copy()
        for t in reversed(cells):
            prev = cells[t]
            if t in carry:
                carry = {v: c or carry[t] for v, c in prev.items()}
                cells[t] = carry
            else:
                for v, c in carry.items():
                    prev[v] = prev.get(v, False) or c
        cells[i] = token
        assert not carry.get(s, False), (p, s, i)


def check(p, d, deep):
    c = certificate(p)
    if not c:
        return
    s, u, q, iv = c
    if not solve(p):
        d["large-prefix"] += 1
        return
    d["certified"] += 1
    d["free"] += not marked(p)
    d["strip"] += q != p
    d["shield"] += bool(iv)
    d["prefix"] += s > 2
    d["delayed"] += bool(witness(SOURCE, q, (0, 1, s, u, len(q))))
    d["seam"] += p[-1][0] != u
    n, x = read_prefix(p[: s - 1])
    assert n < D
    for k in (0, 1, 2, 8):
        a = fill(expand(q, k), s)
        tagged(a, s)
        d["tagged"] += 1
        if not deep or len(a) > 12 or k > 2:
            continue
        if x:
            y = finite(a, s, n, x)
            assert y and y < D, (p, q, s, k, y)
            d["stable"] += 1
        if len(a) <= 9 and (old := normalize(expand(p, k), budget=0)):
            assert old.answer < D, (p, q, k, old)
            d["terms"] += 1
    if deep and len(p) <= 10 and (old := normalize(p, budget=0)):
        assert old.answer == D, (p, c, old)
        d["rank"] += 1


def make(r):
    s = r.randrange(2, 7)
    u = s + r.randrange(1, 5)
    n = u + r.randrange(1, 7)
    p = [(r.randrange(i), r.randrange(i)) for i in range(1, s)]
    p.append((r.randrange(2), 0))
    isolate = r.randrange(2)
    for i in range(s + 1, n):
        lows = [0, 1, *range(s, i)]
        highs = [0, 1, s]
        if i == u:
            p.append((r.choice([s, s, s, *lows]), s))
            continue
        if i > u and isolate:
            lows = [0, 1, *range(u + 1, i)]
            highs.append(u)
        p.append((r.choice(lows), r.choice(highs)))
    p.append((r.choice([u, u, u, n - 1, *range(s, n)]), u))
    validate(tuple(p))
    return tuple(p)


def main(full):
    assert marked_nf(SOURCE) == D == BASE
    stats = Counter()
    for n in range(4, 7 if full else 6):
        for p in tables(2, n):
            if p[-1][1] >= 3:
                check(p, stats, True)
        print(n, stats, flush=True)
    for txt in (
        "00 00 22 12 41 33",
        "00 10 22 03 41 33",
        "00 10 22 12 41 33",
        "00 00 12 20 33",
        "00 10 10 00 41 33 13 71 66",
    ):
        p = parse(txt)
        validate(p)
        assert solve(p) == D
        check(p, stats, True)
    for txt in ("00 11 22 33", "00 10 22 31 33", "00 10 22 11 41 53"):
        p = parse(txt)
        validate(p)
        assert certificate(p) is None
    r = Random(864571)
    for i in range(14000 if full else 500):
        check(make(r), stats, i % 10 == 0)
        stats["random"] += 1
        if i % 3500 == 3499:
            print(i + 1, stats, flush=True)
    print("OK", stats)


if __name__ == "__main__":
    with patch("free_stable_period.solve", return_value=None):
        main("--full" in argv)
