"""Bound an isolated block by a return to an earlier copy of the block.

See free-packet-return.zh-CN.md. Coordinates are one-based. The rank
comparison works in every height >= 2. The combined solver uses two rows.
"""

from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, fmt, move, parse, validate
from free_duplicate import expose
from free_peel import quick
from free_projective import solve as evaluate, red
from free_transfer import Pair, simultaneous


class Packet(NamedTuple):
    p: Row
    a: int
    b: int

    def valid(self) -> bool:
        p, a, b = self
        if not 1 < a <= b <= len(p) or len(p[0]) < 2 or any(p[a - 1][1:]):
            return False
        if any(0 < t < a for c in p[a:b] for t in c):
            return False
        return all(not any(a < t <= b for t in c) and a not in c[2:] for c in p[b:])

    def certificate(self):
        """Map into upper(). High rows may also point at column one."""
        from free_return import Map

        if not self.valid():
            raise ValueError("not an isolated block")
        p, a, b = self
        image = tuple(i if i <= 1 or i > b else min(b, i + b - a) for i in range(len(p) + 1))
        return Map(image, tuple(2 if i == a else 0 for i in range(len(p) + 1)))

    def body(self) -> Row:
        p, a, b = self
        return ((0,) * len(p[0]),) + tuple(move(c, a, 1 - a) for c in p[a:b])

    def upper(self) -> Row:
        if not self.valid():
            raise ValueError("external references must respect packet boundaries")
        p, a, b = self

        def addr(v):
            if v <= 1 or v > b:
                return v
            assert v <= a
            return v + b - a

        head = (addr(p[a - 1][0]), 1) + p[a - 1][2:]
        return (
            self.body()
            + tuple(tuple(map(addr, c)) for c in p[1 : a - 1])
            + (head,)
            + tuple(tuple(map(addr, c)) for c in p[b:])
        )

    def lower(self) -> Row:
        """A first-colour lower bound at a following (2,1)."""
        p, a, b = self
        if not self.valid() or a != 2 or p[b : b + 1] != ((2, 1),):
            raise ValueError("first-colour bound requires a return to 2")
        q = p[:2] + tuple(move(c, b + 1, 2 - b) for c in p[b:])
        return simultaneous(q, [Pair(2, 3)])

    def cut(self) -> Row:
        """A direct lower bound, often evaluable by interval peeling."""
        p, a, b = self
        return p[:b] + tuple((f, 0 if g == a else g) for f, g in p[b:])


class Prepared(NamedTuple):
    packet: Packet
    copies: tuple[int, ...]


def prepare(p: Row) -> Prepared | None:
    if len(p) < 5 or len(p[0]) != 2 or p[1][1]:
        return
    try:
        b = p.index((2, 1), 2)
    except ValueError:
        return
    if b <= 2 or b == len(p) - 1 or any(1 in c for c in p[2:b]):
        return
    if not (step := expose(p, 2, b + 1)):
        return
    p, copies = step
    z = Packet(p, 2, b)
    assert z.valid()
    return Prepared(z, copies)


class Answer(NamedTuple):
    n: Row
    rule: str
    copies: tuple[int, ...]


@lru_cache(4096)
def solve(p: Row) -> Answer | None:
    if not (v := prepare(p)):
        return
    z, blocks = v
    from free_solver import read_prefix

    state = read_prefix(z.body())
    if not state or not state[1]:
        return
    top = evaluate(z.upper(), z.b, *state)
    if not top:
        return
    x = red(z.lower())
    if x is not None:
        assert x <= top.n, (p, z, top, x)
        if x == top.n:
            return Answer(x, "transfer", blocks)
    q = z.cut()
    if q != z.p and (n := quick(q)):
        assert n <= top.n, (p, z, top, n)
        if n == top.n:
            return Answer(n, "peel", blocks)


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    if v := prepare(p):
        z, blocks = v
        print("copies", blocks)
        print("source", fmt(z.p))
        print("upper", fmt(z.upper()))
        print("lower X", fmt(z.lower()))
        print("lower N", fmt(z.cut()))
    if a := solve(p):
        print(a.rule, fmt(a.n))
    else:
        print("OUTSIDE")
