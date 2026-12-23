"""Discard the unreferenced part of every *new* period.

Arbitrary height. The initial tail is kept in full, and may itself have
arbitrary high references to the outer prefix. See free-period-tail.zh-CN.md.
"""

from __future__ import annotations
from typing import NamedTuple
from free_bms import Row, control, expand, fmt, parse, validate, move


class Repeat(NamedTuple):
    """A later occurrence of an interval without incoming edges."""

    root: int
    first: int
    later: int
    width: int
    row: int

    def valid(self, p: Row) -> bool:
        r, a, b, w, j = self
        if not (
            1 <= r < a and 0 < w and a + w <= b and b + w <= len(p) + 1 and 1 <= j <= len(p[0])
        ):
            return False
        for k in range(w):
            c = p[b + k - 1]
            for i, t in enumerate(c):
                if not t:
                    continue
                if r <= t < b or p[a + k - 1][i] != (t - b + a if t >= b else t):
                    return False
        return all(not any(b <= t < b + w for t in c) for c in p[b + w - 1 :])

    def upper(self, p: Row) -> Row:
        if not self.valid(p):
            raise ValueError("no earlier matching interval")
        r, a, b, w, j = self
        target = (0,) * (j - 1) + (r,) + (0,) * (len(p[0]) - j)
        return p[: b - 1] + (target,) + tuple(move(c, b + w, 1 - w) for c in p[b + w - 1 :])


class Period(NamedTuple):
    u: int
    m: int
    row: int

    def result(self, p: Row) -> Row:
        if period(p) != self:
            raise ValueError("the tail is still referenced")
        u, m, j = self
        head = p[-1][: m - 1] + p[u - 1][m - 1 :]
        return p[:-1] + (head, move(p[-1], u, len(p) - u))

    def steps(self, p: Row, k: int):
        """For the forward inequality produce the k interval comparisons."""
        if period(p) != self:
            raise ValueError("invalid period")
        u, m, j = self
        t = len(p) - 1 - u
        for i in range(k, 0, -1):
            yield Repeat(u, u + 1, u + i * (1 + t) + 1, t, j)


def period(p: Row):
    if len(p) < 3:
        return
    m = control(p[-1])
    if m < 2:
        return
    u = p[-1][m - 1]
    if u >= len(p) - 1 or max(p[-1][: m - 1]) != u:
        return
    if any(u in c for c in p[u:-1]):
        return
    j = max(i for i, a in enumerate(p[-1][: m - 1], 1) if a == u)
    return Period(u, m, j)


def shorten(p: Row):
    if z := period(p):
        return z.result(p)


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    if z := period(p):
        q = z.result(p)
        print(fmt(q))
        for k in range(1, 3):
            print("index", k, fmt(expand(p, k)))
            print("upper", 2 * k - 1, fmt(expand(q, 2 * k - 1)))
    else:
        print("OUTSIDE")
