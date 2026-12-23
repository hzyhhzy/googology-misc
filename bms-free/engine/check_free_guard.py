"""Verify guard closure, the lifted label assignments and the rank comparisons."""

from __future__ import annotations
from collections import Counter
from functools import lru_cache
from random import Random
import argparse

from free_bms import control, expand, tables, parse
from free_bounds import safe, lower, raise_top, shorten_top, ancestor
from free_guard import certify, labels, blank, covers, shorten_inner, raise_inner
from free_solver import normalize


@lru_cache(16384)
def rank(p):
    out = normalize(p, budget=0)
    return out and out.answer


def lift(p, a, t, k, d):
    """One certificate for each image of anchor a. Compute actual tag arrays."""
    q = expand(p, k)
    m = control(p[-1])
    u = p[-1][m - 1] if m else len(p)
    w = len(p) - u
    if u > a:
        z = t[:-1] + t[u:-1] * k
        yield q, a, z
    else:
        for j in range(k + 1):
            z = t[:u] + sum((t[u:-1] if i == j else blank(t[u:-1]) for i in range(k + 1)), ())
            yield q, a + j * w, z
            if m and k:
                d["anchor" if a == u else "earlier"] += 1


def check_lift(p, a, c, t, d, k):
    assert c.valid(p, a, t)
    for q, b, z in lift(p, a, t, k, d):
        assert c.valid(q, b, z), (p, a, c, t, k, q, b, z)
        for i, x in enumerate(z):
            if x in c.keep:
                assert ancestor(q, i, c.row - 1, b), (q, z, b, i, c)
                d["protected"] += 1
        d["lift"] += 1
        yield q, b, z


def run(p, d, deep):
    h = len(p[0])
    d["tables"] += 1
    for a in range(1, len(p)):
        for r in range(1, h + 1):
            t = labels(len(p), a)
            c = certify(p, r, a)
            if r == h - 1:
                assert c.keep == safe(p, a)
                d["penultimate"] += 1
            if r == h:
                assert c.keep == {i for i in range(a, len(p) + 1) if ancestor(p, i, h - 1, a)}
                d["highest"] += 1
            list(check_lift(p, a, c, t, d, 2))
            d["cert"] += 1
    for moves, drop, key in (
        (shorten_top, True, "short-top"),
        (raise_top, False, "raise-top"),
        (shorten_inner, True, "short-low"),
        (raise_inner, False, "raise-low"),
    ):
        for q, i, j in moves(p):
            s, u = (q, p) if drop else (p, q)
            assert covers(s, u), (s, u)
            d[key] += 1
            if deep and (x := rank(s)) and (y := rank(u)):
                assert x <= y, (s, u, i, j, x, y)
                d["ranks"] += 1
    if deep and h >= 3:
        # One nontrivial column embedding, with zero padding on the left.
        q = ((0,) * h,) + tuple(tuple(x + (x > 0) for x in c) for c in p)
        assert covers(p, q, (0,) + tuple(range(2, len(q) + 1)))
        assert not covers(p, q, (0,) * (len(p) + 1))


def random_paths(d, count):
    rng = Random(310812)
    for _ in range(count):
        h = rng.randrange(3, 7)
        n = rng.randrange(4, 9)
        p = tuple(tuple(rng.randrange(i) for _ in range(h)) for i in range(1, n + 1))
        r = rng.randrange(1, h - 1)
        a = rng.randrange(1, n)
        t = labels(n, a)
        c = certify(p, r, a)
        d["long"] += 1
        for j in range(8):
            if a == len(p):
                break
            n = rng.randrange(a + 1, len(p) + 1)
            p, a, t = rng.choice(list(check_lift(p[:n], a, c, t[: n + 1], d, rng.randrange(1, 4))))
            d["transitions"] += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    d = Counter()
    for h, n in [(2, 4), (3, 3), (4, 3)] + ([(2, 5), (3, 4)] if args.full else []):
        for p in tables(h, n):
            run(p, d, args.full or n < 4)
        print(h, n, d, flush=True)
    random_paths(d, 1600 if args.full else 100)
    print("OK", d)
