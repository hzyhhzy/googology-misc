"""Packet replacement on logical columns and independent solver comparisons."""

from collections import Counter
from random import Random
import sys
from unittest.mock import patch

from free_bms import Row, control, expand, move, parse, tables, validate
from free_packet_return import prepare, solve
from free_solver import normalize


# -1 for a seed, 0 for an ordinary column, and positive for a return to a seed.
def render(p: Row, kinds, r: Row, right):
    out = []
    address = [0]
    for i, (c, v) in enumerate(zip(p, kinds, strict=True), 1):
        if v:
            assert not any(c[1:])
        if v > 0:
            assert v < i and kinds[v - 1] == -1
        assert all(not t or not kinds[t - 1] for t in c[2:])
        a = len(out) + 1
        f = tuple(address[t] for t in c)
        address.append(a)
        if v > 0 and right:
            out.append((f[0], address[v]) + f[2:])
        else:
            out.append(f)
            if (v < 0 and right) or (v > 0 and not right):
                out.extend(move(z, 1, a - 1) for z in r[1:])
    x = tuple(out)
    validate(x)
    return x


def simultaneous(p, kinds, r, d, deep):
    x, y = (render(p, kinds, r, b) for b in (False, True))
    d["pairs"] += 1
    if deep and max(len(x), len(y)) <= 9:
        a = normalize(x, budget=0)
        b = normalize(y, budget=0)
        if a and b:
            assert a.answer <= b.answer, (p, kinds, r, x, y, a, b)
            d["ranks"] += 1
            d["strict"] += a.answer < b.answer
    v = kinds[-1]
    if v:
        s, t = (render(p[:-1], kinds[:-1], r, b) for b in (False, True))
        if v < 0:
            assert len(x) == len(s) + 1 and y[len(t)][1:] == x[-1][1:]
            d["seed"] += 1
        else:
            q = expand(y, 1)
            assert q[: len(t)] == t
            assert len(x) == len(s) + len(r)
            assert q[len(t)][1:] == x[len(s)][1:]
            assert q[len(t) + 1 : len(t) + len(r)] == tuple(
                move(z, len(s) + 1, len(t) - len(s)) for z in x[len(s) + 1 :]
            )
            d["return"] += 1
        return
    m = control(p[-1])
    a = p[-1][m - 1] if m else len(p)
    d["high-seam"] += m == 2 and kinds[a - 1] != 0
    for k in (0, 1, 2, 4):
        j = k if m else 0
        q = expand(p, j)
        w = len(p) - a
        tags = list(kinds[:-1])
        for i in range(1, j + 1):
            tags.extend(v + i * w if v >= a else v for v in kinds[a - 1 : -1])
        assert render(q, tags, r, False) == expand(x, j)
        assert render(q, tags, r, True) == expand(y, j)
        d["terms"] += 1
        if not m:
            break


def sample(z):
    h = z.randrange(2, 6)
    n = z.randrange(2, 11)
    r = tuple(tuple(z.randrange(i) for _ in range(h)) for i in range(1, z.randrange(2, 6)))
    kinds = [-1]
    plain = [0]
    seeds = [1]
    p = [(0,) * h]
    for i in range(2, n + 1):
        v = z.choice((0, 0, 0, -1, z.choice(seeds), z.choice(seeds)))
        c = (z.randrange(i),) + (0,) * (h - 1)
        if v == -1:
            seeds.append(i)
        if v == 0:
            c = (c[0], z.randrange(i)) + tuple(z.choice(plain) for _ in range(h - 2))
            plain.append(i)
        p.append(c)
        kinds.append(v)
    return tuple(p), tuple(kinds), r


def check(p, d, deep):
    v = prepare(p)
    if not v:
        return
    z, blocks = v
    d["prepared"] += 1
    d["copies"] += len(blocks)
    assert tuple(sorted(set(blocks), reverse=True)) == blocks
    for q in (z.upper(), z.lower(), z.cut()):
        validate(q)
    if not (x := solve(p)):
        return
    d[x.rule] += 1
    if not deep:
        return
    old = normalize(p, budget=0)
    if old:
        assert old.answer == x.n, (p, x, old)
        d["known"] += 1
    for k in range(3) if control(p[-1]) else range(1):
        q = expand(p, k)
        if len(q) <= 11 and (y := normalize(q, budget=0)):
            assert y.answer < x.n, (p, x, q, y)
            d["smaller"] += 1


def main(full):
    d = Counter()
    for n in range(5, 7 if full else 6):
        for p in tables(2, n):
            if p[1][1] == 0 and (2, 1) in p[3:-1]:
                check(p, d, True)
        print(n, d, flush=True)
    for text, want in (
        ("00 10 22 33 21 03", "00 11 22 11 41 50"),
        ("00 10 22 33 21 04", "00 11 22 11 41 50 60"),
        ("00 00 22 33 21 13", "00 11 22 21 44 40"),
        ("00 00 22 33 21 14", "00 11 22 21 44 40 60"),
        ("00 10 22 33 21 13", "00 11 22 21 44 40"),
        ("00 10 22 33 21 14", "00 11 22 21 44 40 60"),
    ):
        p = parse(text)
        assert solve(p).n == parse(want)
        check(p, d, True)
    z = Random(15437)
    for i in range(12000 if full else 400):
        p, kinds, r = sample(z)
        simultaneous(p, kinds, r, d, i % 5 == 0)
        if i % 3000 == 2999:
            print(i + 1, d, flush=True)
    for i in range(3200 if full else 120):
        b = z.randrange(3, 6)
        p = [(0, 0), (z.randrange(2), 0)]
        for j in range(3, b + 1):
            p.append((z.choice([0, *range(2, j)]), z.choice([0, *range(2, j)])))
        p.append((2, 1))
        for j in range(b + 2, b + 2 + z.randrange(1, 5)):
            p.append((z.choice([0, 1, 2, z.randrange(j)]), z.choice([2, 1, z.randrange(j)])))
        check(tuple(p), d, i % 10 == 0)
        d["random"] += 1
    print("OK", d)


if __name__ == "__main__":
    with patch("free_packet_return.solve", return_value=None):
        main("--full" in sys.argv)
