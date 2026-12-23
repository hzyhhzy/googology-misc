"""Verify the two interleaving bounds, including arbitrary later controls."""

from collections import Counter
from random import Random
from unittest.mock import patch
import sys

from check_free_box import direct
from free_bms import control, expand, fmt, tables, validate
from free_guard import covers
from free_solver import normalize
from free_period_tail import Repeat, period


def step(p, z, k, d):
    r, a, b, w, j = z
    q = z.upper(p)
    validate(q)
    if b + w == len(p) + 1:
        y = expand(q, 1)
        # Entire original prefix and the corresponding positions in the new copy.
        direct(p, y, tuple(range(b)) + tuple(b + t - r for t in range(a, a + w)))
        d["end"] += 1
        return
    m = control(p[-1])
    u = p[-1][m - 1] if m else len(p)
    assert not b <= u < b + w
    x = expand(p, k)
    copies = k if u < b else 0
    for i in range(copies, -1, -1):
        h = i * (len(p) - u)
        z1 = Repeat(r + h, a + h, b + h, w, j) if u <= r else Repeat(r, a, b + h, w, j)
        assert z1.valid(x), (p, z, i, k, x, z1)
        x = z1.upper(x)
    assert x == expand(q, k), (p, z, k, q, x)
    d["context"] += 1
    if copies:
        d["new"] += 1
        if u == r:
            d["cut-root"] += 1
        if r < u < b:
            d["reuse"] += 1


def chain(x, y, audit):
    # The reduced table has alternating retained columns and single controllers.
    # Check each bypass, with all higher incoming edges already removed.
    w = list(y)
    assert len(x) == len(y)
    for j in range(len(y[0]) - 1, -1, -1):
        old = tuple(w)
        incoming = {t for c in w for t in c[j + 1 :] if t}
        for i in range(len(y) - 1, -1, -1):
            a = x[i][j]
            b = w[i][j]
            if a:
                while a != b:
                    assert b > a and b not in incoming, (x, y, i, j, a, b)
                    b = w[b - 1][j]
            w[i] = w[i][:j] + (a,) + w[i][j + 1 :]
        if audit:
            assert covers(tuple(w), old), (x, y, j, old, w)
    assert tuple(w) == x


def check(p, v, d, k, extra):
    n = len(p)
    q = v.result(p)
    validate(q)
    # A forward bound with 2k new heads. The smaller bound uses k new ones.
    src = expand(p, k)
    dst = expand(q, 2 * k - 1)
    direct(expand(q, k - 1), src, tuple(range(n)) + tuple(n + i * (n - v.u) for i in range(k)))
    x = src
    for z in v.steps(p, k):
        step(x, z, k, d)
        x = z.upper(x)
    chain(x, dst, extra and len(x) <= 10)
    if extra and len(x) <= 10:
        # A single simultaneous certificate is stronger than the theorem.
        # Some low shortcuts only become available after the higher ones.
        d["one-pass"] += covers(x, dst)
        d["guard"] += 1
    d["items"] += 1


def sample(rng):
    h = rng.randint(2, 7)
    n = rng.randint(3, 12)
    u = rng.randint(1, n - 2)
    m = rng.randint(2, h)

    def col(j):
        return tuple(rng.choice([a for a in range(j) if a != u]) for _ in range(h))

    p = tuple(col(j) for j in range(1, n))
    c = [rng.randrange(u + 1) for _ in range(m - 1)]
    c[rng.randrange(m - 1)] = u
    return p + (tuple(c) + (u,) + (0,) * (h - m),)


def repeat_sample(rng):
    h = rng.randint(1, 6)
    j = rng.randint(1, h)
    r = rng.randint(1, 4)
    a = r + rng.randint(1, 3)
    w = rng.randint(1, 4)
    b = a + w + rng.randint(0, 4)
    p = [tuple(rng.randrange(i) for _ in range(h)) for i in range(1, b)]
    for c in p[a - 1 : a + w - 1]:
        p.append(
            tuple(
                0 if r <= x < a or rng.randrange(4) == 0 else x + b - a if x >= a else x for x in c
            )
        )
    for _ in range(rng.randrange(6)):
        p.append(
            tuple(
                rng.choice([t for t in range(len(p) + 1) if not b <= t < b + w]) for _ in range(h)
            )
        )
    return tuple(p), Repeat(r, a, b, w, j)


def main(full):
    d = Counter()
    for h, n in [(2, 4), (3, 3), (3, 4), (4, 3), (2, 5), (2, 6)] if full else [(2, 4), (3, 3)]:
        for i, p in enumerate(tables(h, n)):
            if not (v := period(p)):
                continue
            q = v.result(p)
            d["tables"] += 1
            d["multirow"] += v.row > 1
            d["higher"] += any(p[v.u - 1][v.m - 1 :])
            for k in (1, 2, 3):
                check(p, v, d, k, i % 13 == 0)
            if n <= 5 or i % 5 == 0:
                x = normalize(p, budget=0)
                if x and (y := normalize(q, budget=0)):
                    assert x.answer == y.answer, (fmt(p), fmt(q), x, y)
                    d["independent"] += 1
        print(h, n, d, flush=True)
    rng = Random(32031)
    for i in range(20000 if full else 600):
        p = sample(rng)
        v = period(p)
        assert v
        check(p, v, d, rng.randrange(1, 6), False)
        p, z = repeat_sample(rng)
        step(p, z, rng.randrange(6), d)
        d["random"] += 1
    print("OK", d)


if __name__ == "__main__":
    with patch("free_period_tail.shorten", new=lambda p: None):
        main("--full" in sys.argv)
