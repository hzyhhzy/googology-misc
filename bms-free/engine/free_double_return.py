"""A relative block with just one occurrence of its own first letter.

A second low return supplies the lower bound even if an intervening low
edge points to column 1. See free-double-return.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from free_activity import last
from free_bms import Row, fmt, move, parse, validate
from free_decide import compare
from free_duplicate import duplicate, expose
from free_projective import solve as evaluate, red

G = (2, 1)


def relative(p: Row, a: int, b: int):
    if not (1 < a <= b <= len(p)) or len(p[0]) != 2 or p[a - 1][1]:
        return
    if any(a < t <= b for c in p[b:] for t in c):
        return
    if any(1 < f < a or 0 < g < a for f, g in p[a:b]):
        return

    def shift(t):
        return t - a + 1 if t >= a else 0

    return ((0, 0),) + tuple((shift(f), shift(g)) for f, g in p[a:b])


def upper(p: Row, a: int, b: int):
    q = relative(p, a, b)
    if q and last(q) == 1 and compare(q) <= 0:
        return p[:a] + ((1, 1),) + tuple(move(c, b + 1, a + 1 - b) for c in p[b:])


class Twice(NamedTuple):
    start: int

    def lower(self, p: Row):
        s = self.start
        if not 1 < s <= len(p) - 3 or p[s - 1][1]:
            return
        if p[s : s + 3] != ((1, 0), (s, 1), (s, 1)) or any(
            s < t <= s + 3 for c in p[s + 3 :] for t in c
        ):
            return
        return p[: s - 1] + ((p[s - 1][0], 1), (1, 0), (0, 1), (0, 1)) + p[s + 3 :]


class Bounds(NamedTuple):
    p: Row
    lo: Row
    hi: Row
    copies: tuple[int, ...]
    repeat: int


def certificate(p: Row):
    if len(p) < 5 or len(p[0]) != 2 or p[1][1]:
        return
    try:
        b = p.index(G, 2)
    except ValueError:
        return
    if b == len(p) - 1 or not any(f == 1 for f, g in p[2:b]):
        return
    if any(g == 1 for f, g in p[2:b]):
        return
    if not (step := expose(p, 2, b + 1)):
        return
    p, copies = step
    v = upper(p, 2, b)
    if not v:
        return
    hi = (v[0], (v[1][0], 1)) + v[2:]
    # Delete the other columns of [3,b] and keep just one low edge to 1.
    q = p[:2] + ((1, 0),) + tuple(move(c, b + 1, 3 - b) for c in p[b:])
    if z := Twice(2).lower(q):
        return Bounds(p, z, hi, copies, 0)
    # Duplicate an initial part of the suffix. Keep only a second G
    # from the unused original. The new copy must have the old head.
    for j, c in enumerate(q[4:-1], 5):
        if c != G:
            continue
        if not (w := duplicate(q, 5, j)):
            continue
        small = w[:4] + (G,) + tuple(move(c, j + 1, 5 - j) for c in w[j:])
        if small != q[:4] + (G,) + tuple(move(c, 5, 1) for c in q[4:]):
            continue
        if z := Twice(2).lower(small):
            return Bounds(p, z, hi, copies, j)


@lru_cache(4096)
def solve(p: Row):
    if not (c := certificate(p)):
        return
    lo = red(c.lo)
    if lo and (u := evaluate(c.hi)):
        assert lo <= u.n, (p, c, lo, u)
        if lo == u.n:
            return lo


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    if v := certificate(p):
        print("copies", v.copies, "repeat", v.repeat)
        print("source", fmt(v.p))
        print("lower X", fmt(v.lo))
        print("upper N", fmt(v.hi))
    a = solve(p)
    print(fmt(a) if a else "OUTSIDE")
