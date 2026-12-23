"""Independent search and simulation checks for the return comparison."""

from __future__ import annotations
import json
import sys
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
from argparse import ArgumentParser

from free_bms import control, expand, tables, parse, validate
from free_return import Map, accept, find
from free_packet_return import Packet
from check_free_packet_return import render, sample
from free_solver import normalize

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def all_maps(n, m, h, block):
    for v in combinations_with_replacement(range(1, m + 1), n):
        f = (0,) + v
        heads = [a for a in range(1, n) if f[a - 1] < f[a] == f[a + 1]]
        if block and not heads:
            continue
        d = [0] * (n + 1)
        for w in product(range(1, h + 1), repeat=len(heads)):
            for a, r in zip(heads, w):
                d[a] = r
            yield Map(f, tuple(d))


def small(h, n, d):
    pool = list(tables(h, n))
    opts = list(all_maps(n, n, h, False))
    for x, y in product(pool, repeat=2):
        for block in (False, True):
            want = any((not block or any(c.level)) and accept(x, y, c) for c in opts)
            got = find(x, y, require_block=block)
            assert bool(got) == want, (x, y, block, got, want)
            d["finite"] += 1
            d["matches"] += want


def irregular(z):
    """Choose a different row for each block. Add extra edges on the right."""
    h = z.randint(1, 5)
    n = z.randint(1, 7)
    p, q = [], []
    f = [0]
    D = [0]
    heads = []

    def extra():
        q.append(tuple(z.randrange(len(q) + 1) for _ in range(h)))

    for _ in range(z.randint(2, 4)):
        extra()
    for i in range(n):
        j = len(q) + 1
        a = len(p) + 1
        size = z.randint(2, min(j - 1, 4)) if i == 0 or z.random() < 0.55 else 1
        d = z.randint(1, h) if size > 1 else h + 1
        t = z.randint(1, j - size)
        x, y = [], []
        for r in range(1, h + 1):
            candidates = [u for u in heads if D[u] >= r]
            src = z.choice(candidates) if r < d and candidates and z.random() < 0.75 else 0
            x.append(src)
            y.append(t if r == d else (f[src] or z.randrange(j)))
        p.append(tuple(x))
        q.append(tuple(y))
        heads.append(a)
        for k in range(1, size):
            p.append(tuple(v - t + a if v >= t and z.random() < 0.75 else 0 for v in q[t + k - 1]))
        f.extend([j] * size)
        D.extend([d] + [0] * (size - 1))
        if z.random() < 0.2:
            extra()
    return tuple(p), tuple(q), Map(tuple(f), tuple(D))


def exercise(p, q, c, d):
    assert accept(p, q, c), (p, q, c)
    f, v = c
    q = q[: f[-1]]
    assert accept(p, q, c)
    a = len(p)
    while f[a] == f[a - 1]:
        a -= 1
    m = v[a] if a < len(p) else control(p[-1])
    while control(q[-1]) > m and m:
        q = expand(q, 1)[: len(q)]
        assert accept(p, q, c)
        d["lower"] += 1
    if a < len(p):
        z = Map(f[: a + 1] + tuple(len(q) + i for i in range(1, len(p) - a + 1)), v)
        assert accept(p, expand(q, 1), z), (p, q, c, z)
        d["reveal"] += 1
        return
    for k in (0, 1, 3) if m else (0,):
        u = p[-1][m - 1] if m else 0
        t = q[-1][m - 1] if m else 0
        b = f[:-1] + tuple(x + i * (len(q) - t) for i in range(1, k + 1) for x in f[u:-1])
        w = v[:-1] + v[u:-1] * k
        assert accept(expand(p, k), expand(q, k), Map(b, w)), (p, q, c, k)
        d["terms"] += 1


def records(full, d):
    z = Random(260711)
    for line, a, b in [("000 111 100 333 222 101", 3, 4), ("00 10 22 33 21", 2, 4)]:
        x = parse(line)
        v = Packet(x, a, b)
        yield x, v.upper(), v.certificate()
    for _ in range(1500 if full else 100):
        p, k, r = sample(z)
        x, y = (render(p, k, r, b) for b in (False, True))
        c = find(x, y)
        assert c, (p, k, r, x, y)
        d["original"] += 1
        yield x, y, c
    for _ in range(3000 if full else 200):
        p, q, c = irregular(z)
        assert find(p, q, require_block=True), (p, q, c)
        if len({s for _, _, _, s in c.blocks()}) >= 2:
            d["mixed"] += 1
        d["varied"] += 1
        yield p, q, c


def checks(full, d):
    for i, (x, y, c) in enumerate(records(full, d)):
        exercise(x, y, c, d)
        if max(len(x), len(y)) <= 8:
            a = normalize(x, budget=0)
            b = normalize(y, budget=0)
            if a and b:
                assert a.answer <= b.answer, (x, y, c, a, b)
                d["rank"] += 1
                d["strict"] += a.answer < b.answer
        yield c.wire(x, y), True
        if i % 3 == 0:
            yield Map((1,) + c.image[1:], c.level).wire(x, y), False
        blocks = list(c.blocks())
        if blocks:
            a, b, t, r = blocks[0]
            v = list(c.level)
            v[a] = 0
            bad = Map(c.image, tuple(v))
            assert not accept(x, y, bad)
            yield bad.wire(x, y), False
            u = list(y[t - 1])
            u[r - 1] = 0
            q = y[: t - 1] + (tuple(u),) + y[t:]
            assert not accept(x, q, c)
            yield c.wire(x, q), False
            if t < len(y) and i % 3 == 2:
                v = list(c.image)
                v[a + 1] = v[a] + 1
                alt = Map(tuple(v), c.level)
                yield alt.wire(x, y), accept(x, y, alt)


def run(batch, d):
    data = "".join(json.dumps(w) + "\n" for w, _ in batch)
    lines = build.run("ReturnProbe", data)
    for line, (w, expected) in zip(lines, batch, strict=True):
        assert json.loads(line) is expected, (w, expected, line)
        d["lean-pass" if expected else "lean-reject"] += 1
    print("Lean", d["lean-pass"], d["lean-reject"], flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true")
    cli.add_argument("--full", action="store_true")
    opt = cli.parse_args()
    d = Counter()
    b = list(checks(opt.full, d))
    print("maps", d, flush=True)
    for h, n in [(1, 4), (2, 3)] + ([(3, 3)] if opt.full else []):
        small(h, n, d)
    print("search", d, flush=True)
    if opt.lean:
        for i in range(0, len(b), 2500):
            run(b[i : i + 2500], d)
    print("OK", d)
