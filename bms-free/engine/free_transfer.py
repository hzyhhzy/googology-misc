"""A later high return pays for an earlier high parent in the first colour.

N is total rank, X counts the original first low zero. The lower table Q
gives X(Q) <= X(P), in general not N(Q) <= N(P). See free-transfer.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, fmt, parse, validate


class Pair(NamedTuple):
    b: int
    e: int

    def valid(self, p: Row):
        b, e = self
        return (
            1 < b < e <= len(p)
            and p[b - 1][1] == 0
            and p[e - 1] == (b, 1)
            and all((not f or f > b) and (g <= 1 or g >= b) for f, g in p[b : e - 1])
        )


def simultaneous(p: Row, sites):
    """Synchronous transfer on disjoint intervals. All sites use old indices."""
    out = list(p)
    prev = 1
    for pair in sites:
        b, e = pair
        if b <= prev or not pair.valid(p):
            raise ValueError("expected ordered disjoint intervals with a return to 1")
        out[b - 1] = p[b - 1][0], 1
        out[e - 1] = 0, 1
        prev = e
    return tuple(out)


def bounds(p: Row):
    """Delete incompatible intermediate edges for the lower comparison only."""
    if not p or len(p[0]) != 2:
        return
    for e, (b, g) in enumerate(p, 1):
        if g != 1 or b <= 1 or p[b - 1][1]:
            continue
        pair = Pair(b, e)
        a = (
            p[:b]
            + tuple((f if f > b else 0, h if h <= 1 or h >= b else 0) for f, h in p[b : e - 1])
            + p[e - 1 :]
        )
        q = simultaneous(a, [pair])
        up = p[: b - 1] + ((p[b - 1][0], 1),) + p[b:]
        yield pair, q, up


def routes(p, read, red):
    """read gives total rank or None. red uses the same table and its rank."""
    for pair, q, up in bounds(p):
        n = read(up)
        if n and (a := read(q)) and (x := red(q, a)):
            assert x <= n, (p, pair, q, up, x, n)
            if x == n:
                yield n, pair


@lru_cache(4096)
def quick(p):
    """Root 2 with two independent ways of computing the endpoints."""
    if len(p) < 3 or len(p[0]) != 2 or p[1][1]:
        return
    import free_projective as tree
    import free_port_marks as marks
    import free_port_word as words

    for pair, q, up in bounds(p):
        if pair.b != 2:
            continue
        x = tree.red(q) or marks.red(q)
        if not x:
            continue
        y = tree.direct(up) or tree.solve(up) or marks.solve(up) or words.solve(up)
        if y:
            assert x <= y.n, (p, pair, q, up, x, y)
            if x == y.n:
                return x, pair


if __name__ == "__main__":
    import sys
    from free_solver import normalize, simple_red

    p = parse(" ".join(sys.argv[1:]))
    if validate(p) != 2:
        raise SystemExit("expected two rows")
    for pair, q, up in bounds(p):
        print("interval", *pair)
        a = normalize(q, budget=0)
        b = normalize(up, budget=0)
        x = simple_red(q, a.answer) if a else None
        print("lower X", fmt(q), "->", fmt(x) if x else "?")
        print("upper N", fmt(up), "->", fmt(b.answer) if b else "?")
        if b and x == b.answer:
            print("N = X =", fmt(x))
