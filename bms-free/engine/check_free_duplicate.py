"""Verify both rank comparisons by actual expanded tables of all cut types."""

from collections import Counter
from functools import lru_cache
from random import Random
import sys

from free_bms import control, expand, tables, validate, fmt
import free_duplicate as dup
from free_solver import normalize


def direct(s, t, b=0, gap=0):
    image = [i if i <= b else i + gap for i in range(len(s) + 1)]
    assert image[-1] <= len(t)
    for i, c in enumerate(s, 1):
        for x, y in zip(c, t[image[i] - 1], strict=True):
            assert not x or y == image[x], (s, t, b, gap, i, x, y)


def paired(p, q, a, b, k, stats):
    m = control(p[-1])
    u = p[-1][m - 1] if m else len(p)
    r = dup.allowed(p, a, b)
    x, y = expand(p, k), expand(q, k)
    w = b + 1 - a

    if u > b:
        stats["inside"] += 1
        z = dup.duplicate(x, a, b)
        if z is not None:
            assert z == y
        else:
            assert k == 0 and m and not dup.incoming(x, a, b)
            direct(x, y, b, w)
            assert dup.duplicate(expand(p, k + 1), a, b) == expand(q, k + 1)
            assert expand(q, k + 1)[: len(y)] == y
            stats["unused-inside"] += 1
        return

    if u == a:
        stats["head"] += 1
        v = dup.duplicate(x, a, b)
        if v is not None:
            assert v == y
        else:
            direct(x, y, b, w)
        direct(y, expand(p, k + 1), b, len(p) - b - 1)
        return

    assert u < a
    d = len(p) - u
    stats["before"] += 1
    unused = not dup.incoming(x, a + d * k, b + d * k)
    # Apply the induction hypothesis before the one-way comparison.
    for j in reversed(range(k if unused else k + 1)):
        x = dup.duplicate(x, a + d * j, b + d * j)
        assert x
    if unused:
        i, t = a + (d + w) * k, b + (d + w) * k
        assert not dup.incoming(x, i, t)
        z = dup.put(x, i, t, r)
        direct(x, z, t, w)
        stats["unused"] += 1
        x = z
    assert x == y
    x = expand(p, k + 1)
    for j in reversed(range(k + 1)):
        x = dup.duplicate(x, a + d * j, b + d * j)
        assert x
    assert x[: len(y)] == y


@lru_cache(30000)
def old(p):
    v = normalize(p, budget=0)
    return v.answer if v else None


def test(p, stats, read):
    stats["tables"] += 1
    edges = set(dup.copies(p))
    assert {((a, b), q) for q, (a, b) in edges} == {
        ((a, b), q)
        for b in range(1, len(p))
        for a in range(1, b + 1)
        if (q := dup.duplicate(p, a, b))
    }
    for q, (a, b) in edges:
        validate(q)
        stats["certificates"] += 1
        rows = dup.incoming(p, a, b)
        if len(rows) > 1:
            stats["mixed"] += 1
        assert (p, (a, b)) in set(dup.folds(q))
        for k in (0, 1, 2):
            paired(p, q, a, b, k, stats)
        if read and (x := old(p)) and (y := old(q)):
            assert x == y, (fmt(p), a, b, fmt(q), fmt(x), fmt(y))
            stats["old"] += 1


def randoms(total):
    rng = Random(529729)
    for _ in range(total):
        h = rng.randrange(2, 8)
        n = rng.randrange(3, 13)
        a = rng.randrange(1, n)
        b = rng.randrange(a, n)
        i = rng.randrange(b + 1, n + 1)
        r = rng.randrange(h)
        p = []
        for j in range(1, n + 1):
            cells = list(range(j)) if j <= b else list(range(a)) + list(range(b + 1, j))
            c = [rng.choice(cells) for _ in range(h)]
            if j > b and (j == i or rng.randrange(5) == 0):
                c[r] = a
            p.append(tuple(c))
        yield tuple(p)


if __name__ == "__main__":
    full = "--full" in sys.argv
    groups = [(2, 4), (3, 3), (4, 3)] + ([(2, 5), (3, 4), (5, 3)] if full else [])
    stats = Counter()
    for h, n in groups:
        for p in tables(h, n):
            test(p, stats, True)
        print(h, n, stats, flush=True)
    for p in randoms(20000 if full else 500):
        test(p, stats, False)
    print("OK", stats)
