"""The final high cut is at the root immediately before a local fan.

Low returns from the fan to the outer root mark a second colour. At the
limit, a shorter weighted fan controls all of them. See free-fan-cut.zh-CN.md.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from arithmetic import times
from free_bms import Row, fmt, parse, validate
from free_colour import Position, start
from free_fan import KAPPA, o
from free_open import E
from free_open_high import lift
from free_port import Answer, ONE, phi
from free_terminal import coefficient
from free_weighted import scan


class Cut(NamedTuple):
    s: int
    local: Row
    target: int
    root: bool

    def cold_index(self):
        """A plain local fan whose preceding root already carries the base."""
        q = tuple((f, int(g == 2)) for f, g in self.local)
        if not o.level(coefficient(q, self.target, o.ONE)):
            return
        a = coefficient(q, self.target, KAPPA)
        assert o.cmp(a, KAPPA) > 0
        return (o._term(1, o.relocate(a, 1, 2)),)

    def cells(self, d):
        return tuple(
            Position(f, None if g == 2 else start(d if g else ONE), False) for f, g in self.local
        )

    def opened(self, d):
        if not self.local[0][1]:
            from free_forest import FIRST
            from free_open_high import specialize

            base = o.read_standard(d)
            if o.cmp(base[0].body[-1:], FIRST) >= 0 and (v := self.cold_index()):
                return o.encode(specialize(v, base))
            return
        c = self.cells(d)
        hi = Position(self.target, None, False)
        pulses, y = scan(c + (hi,))
        if pulses[-1].index != len(c) + 1:
            return
        if not self.root:
            lo = Position(self.target, start(ONE), False)
            steps, _ = scan(c + (lo,))
            if steps[-1].index != len(c) + 1:
                return
        return y


def analyze(p: Row):
    if len(p) < 4 or len(p[0]) != 2:
        return
    a, s = p[-1]
    b = s + 1
    if s < 2 or a < b or max(p[s - 1]) > 1:
        return
    if not p[s][1] and (not p[s - 1][1] or any(g == 1 for f, g in p[s:-1])):
        return
    if any(1 < f < s or g not in (0, 1, b) for f, g in p[s:-1]):
        return
    if not any(f == 1 for f, g in p[s - 1 : -1]) or not any(f == s for f, g in p[s:-1]):
        return
    local = tuple((max(f - s, 0), 2 if g == b else g) for f, g in p[s:-1])
    return Cut(s, local, a - s, p[s][0] == s)


@lru_cache(8192)
def index(p: Row):
    if c := analyze(p):
        if not c.local[0][1]:
            return c.cold_index()
        if y := c.opened(E):
            return lift(o.read_standard(y))


def solve(p: Row, read=None):
    if not (v := index(p)):
        return
    s = p[-1][1]
    if s == 2:
        n = x = ONE
    elif read and (u := read(p[: s - 1])) and u[1]:
        n, x = u
    else:
        return
    y = o.encode(phi(v, o.read_standard(x)))
    return Answer(times(n, y), y)


if __name__ == "__main__":
    from sys import argv
    from free_solver import read_prefix

    p = parse(" ".join(argv[1:]))
    validate(p)
    if v := solve(p, read_prefix):
        print("N", fmt(v.n))
        print("X", fmt(v.x))
    else:
        print("OUTSIDE")
