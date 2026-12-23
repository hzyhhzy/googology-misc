"""Test the inductive cases and independent projections of free_transfer."""

from __future__ import annotations
from collections import Counter
from functools import lru_cache
from random import Random
import sys

from free_bms import expand, validate, control, tables, fmt
from free_activity import last
from free_transfer import Pair, simultaneous, bounds
from free_solver import normalize, simple_red
from unittest.mock import patch


@lru_cache(8192)
def value(p):
    n = normalize(p, budget=0)
    if n:
        x = simple_red(p, n.answer)
        if x:
            return x, n.answer
    return None, n and n.answer


def direct(p, q):
    return len(p) == len(q) and all(
        all(not x or x == y for x, y in zip(a, b)) for a, b in zip(p, q)
    )


def step(p, sites, k, d):
    q = simultaneous(p, sites)
    n = len(p)
    assert q[0] == p[0] == (0, 0)
    if n == sites[-1].e:
        b = sites[-1].b
        assert last(q) <= b
        f = p[b - 1][0]
        r = p[: b - 1] + ((f, 1),)
        assert simultaneous(r, sites[:-1]) == q[:b]
        small = p[:b] + (p[-1],)
        assert small[:b] == p[:b] and small[-1] == (b, 1)
        assert all(x == 0 or x > b for x, y in p[b:-1])
        d["end"] += 1
        return
    assert p[-1] == q[-1]
    m = control(p[-1])
    u = p[-1][m - 1] if m else n
    y = expand(q, k)
    if u == 1:
        if m == 1:
            for j in range(k + 1):
                offset = j * (n - 1)
                assert y[offset : offset + n - 1] == tuple(
                    tuple(i + offset if i else i for i in c) for c in q[:-1]
                )
            assert simultaneous(p[:-1], sites) == q[:-1]
            d["low-root"] += 1
            return
        if not k:
            mix = p[:-1]
        else:
            r = expand(q, k - 1)
            mix = (
                p[:-1]
                + ((p[-1][0], 0),)
                + tuple(tuple(i + n - 1 if i else i for i in c) for c in r[1:])
            )
            validate(mix)
        assert simultaneous(mix, sites) == y
        d["high-root"] += 1
        return
    x = expand(p, k)
    moves = list(sites)
    if u < n:
        for j in range(1, k + 1):
            delta = (n - u) * j
            moves.extend(Pair(b + delta, e + delta) for b, e in sites if b >= u)
    v = simultaneous(x, moves)
    assert direct(y, v), (p, sites, q, k, x, y, v)
    assert all(c == t or (c == (0, 1) and t[1] == 1) for c, t in zip(y, v))
    if y != v:
        d["orphan"] += 1
    if len(moves) > len(sites):
        d["copied"] += 1
    if any(b == u for b, e in sites) and m == 2 and k:
        d["rewrite"] += 1
    d["ordinary"] += 1


def compare(p, q, d):
    x, n = value(p)
    a, b = value(q)
    if x and a:
        assert a <= x, (fmt(p), fmt(q), fmt(a), fmt(x))
        d["red"] += 1
        if a < x:
            d["red-strict"] += 1
    if n and b and n < b:
        d["fails-for-rank"] += 1


def random_instance(r):
    p = [(0, 0)]
    z = []

    def append():
        n = len(p)
        p.append((r.randrange(n + 1), r.randrange(n + 1)))

    for j in range(r.randint(1, 4)):
        for i in range(r.randrange(3)):
            append()
        b = len(p) + 1
        p.append((r.randrange(b), 0))
        for i in range(r.randrange(5)):
            p.append(
                (
                    r.choice([0] + list(range(b + 1, len(p) + 1))),
                    r.choice([0, 1] + list(range(b, len(p) + 1))),
                )
            )
        p.append((b, 1))
        z.append(Pair(b, len(p)))
    for i in range(r.randrange(6)):
        append()
    if r.randrange(2):
        b, e = r.choice(z)
        p.append((r.randrange(len(p) + 1), r.choice([1, b, e])))
    return tuple(p), z


def main(full):
    d = Counter()
    for n in range(3, 7 if full else 6):
        for i, p in enumerate(tables(2, n)):
            for z, q, v in bounds(p):
                assert direct(p, v)
                a = list(q)
                a[z.b - 1] = p[z.b - 1]
                a[z.e - 1] = p[z.e - 1]
                s = tuple(a)
                assert z.valid(s) and direct(s, p)
                assert simultaneous(s, [z]) == q
                d["single"] += 1
                if p == s:
                    d["intact"] += 1
                if n < 6 or i % 11 == 0:
                    compare(p, q, d)
                    x, _ = value(q)
                    w, y = value(v)
                    if x and y:
                        assert x <= y
                        if x == y:
                            t, m = value(p)
                            assert not m or m == x
                            assert not t or t == x
                            d["matched"] += 1
                for k in range(3):
                    step(s, [z], k, d)
        print(n, d, flush=True)
    rng = Random(302339)
    for i in range(20000 if full else 1800):
        p, z = random_instance(rng)
        q = simultaneous(p, z)
        if len(p) <= 7 and i % 3 == 0:
            compare(p, q, d)
        step(p, z, rng.randrange(5), d)
        d["multi"] += len(z) > 1
        d["random"] += 1
    print("OK", d)


if __name__ == "__main__":
    with patch("free_transfer.quick", new=lambda p: None):
        main("--full" in sys.argv)
