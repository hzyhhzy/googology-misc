"""Independent projections and reverse prefixes for free_upper_box."""

from collections import Counter
from random import Random
import sys

from free_bms import control, expand, tables, validate
from free_box import Box
from free_upper_box import UpperBox, boxes
from check_free_box import direct


def rewrite(p, z, w, k):
    for j in range(k, -1, -1):
        v = UpperBox(p, z.a + j * w, z.b + j * w, z.r)
        assert v.valid(witness=False), (v, z)
        if not z.exposed():
            assert not v.exposed()
        p = v.run(witness=False)[0]
        validate(p)
    return p


def check(z, k, stats):
    p, a, b, r = z.p, z.a, z.b, z.r
    q, t = z.run()
    validate(q)
    if r == len(p[0]):
        assert q == Box(p, a, b).result()
    m = control(p[-1])
    u = p[-1][m - 1] if m else len(p)
    x, y = expand(p, k), expand(q, k)
    if u > b:
        s = UpperBox(x, a, b, r)
        assert s.valid()
        v = s.result()
        if m > r and p[u - 1][r - 1] == a:
            assert z.exposed()
            skip = b - a + 1
            w = len(q) - t[u]
            gaps = {len(q) + j * w + i for j in range(k) for i in range(1, skip + 1)}
            direct(v, y, [i for i in range(len(y) + 1) if i not in gaps])
            stats["overwritten"] += 1
            if y != v:
                stats["strict-shape"] += 1
        else:
            assert v == y, (z, k, v, y)
            stats["right"] += 1
    elif u < a:
        assert rewrite(x, z, len(p) - u, k) == y
        stats["left"] += 1
    else:
        assert u == a and m == r
        w = len(p) - a
        v = rewrite(x, z, w, k)
        assert y[: len(v)] == v
        other = UpperBox(p[:-1], a, b, r)
        if other.valid():
            t = rewrite(expand(p, k + 1), z, w, k + 1)
            assert t[: len(y)] == y
            stats["repeat"] += 1
        else:
            big = expand(p, 2 * k + 2)
            f = list(range(b + 1))
            for j in range(k + 1):
                base = b + 2 * j * w
                f.append(base + 1)
                f.extend(range(base + w + 1, base + 2 * w + 1))
            direct(y, big, f)
            stats["once"] += 1


def random_box(rng):
    h = rng.randrange(2, 7)
    n = rng.randrange(3, 13)
    a, b = sorted(rng.choices(range(1, n), k=2))
    r = rng.randrange(1, h)
    force = rng.randrange(b + 1, n + 1)
    p = []
    for j in range(1, n + 1):
        allowed = list(range(j)) if j <= b else list(range(a)) + list(range(b + 1, j))
        if j == force or j > b and rng.random() < 0.3:
            c = tuple(rng.choice(allowed) for _ in range(r - 1)) + (a,) + (0,) * (h - r)
        else:
            c = tuple(rng.choice(allowed) for _ in range(h))
        p.append(c)
    return UpperBox(tuple(p), a, b, r)


def run(full):
    from free_solver import normalize

    stats = Counter()
    sizes = [(2, 4), (3, 3)]
    if full:
        sizes.extend([(3, 4), (4, 3), (2, 5)])
    for h, n in sizes:
        for p in tables(h, n):
            seq = list(boxes(p, include_top=True))
            expected = [
                v
                for b in range(1, n)
                for a in range(1, b + 1)
                for r in range(1, h + 1)
                if (v := UpperBox(p, a, b, r)).valid()
            ]
            assert seq == expected, (p, seq, expected)
            for z in seq:
                if z.exposed():
                    stats["exposed"] += 1
                if z.r == 1:
                    stats["low"] += 1
                stats["total"] += 1
                for k in range(3):
                    check(z, k, stats)
                if h > 2 and n > 3 and (z.r > 1 or len(z.result()) > 6):
                    continue
                if z.r < h:
                    y = normalize(p, budget=0)
                    if y:
                        w = normalize(z.result(), budget=0)
                        if w:
                            assert y.answer <= w.answer, (z, y, w)
                            if not z.exposed():
                                assert y.answer == w.answer, (z, y, w)
                            stats["ranks"] += 1
                            if y.answer < w.answer:
                                stats["strict"] += 1
        print(h, n, stats, flush=True)
    rng = Random(1704)
    for _ in range(24000 if full else 900):
        z = random_box(rng)
        assert z.valid()
        check(z, rng.randrange(6), stats)
        stats["random"] += 1
    print("OK", stats)


if __name__ == "__main__":
    run("--full" in sys.argv)
