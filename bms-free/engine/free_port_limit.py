"""Final high cuts across whole fans, with optional empty low cells.

Only the finite expansion terms are evaluated by the ordinary fan theorem.
The limiting low word is read at a concrete epsilon first, never by
substituting a packet directly for the last high control of the input.
See free-port-limit.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from arithmetic import next_epsilon, times
from free_bms import Row, fmt, parse, validate
from free_fan import o, KAPPA
from free_lift import reach, EPS, E0
from free_open_high import lift
from free_port_marks import program, read, word
from free_port_word import Unit
from words import copies, letter

BASE = next_epsilon(E0)


class Limit(NamedTuple):
    s: int
    units: tuple[Unit, ...]
    large: bool

    def opened(self, p: Row, d: Row, full=False):
        """Supremum of the opened finite terms, at d > epsilon zero."""
        weight = next_epsilon(d) if self.large else E0
        end = copies(letter(p[-1][1], 2), weight)
        units = self.units
        if full:
            units = tuple(c if c.low else c._replace(low=1) for c in units)
        w, blocks = word(units, self.s, d, end)
        state = read(w, blocks, self.s, d, cold=not p[self.s - 1][1])
        return state.both if full or p[self.s - 1][0] else state.mark


def analyze(p: Row, s=2):
    if len(p) < 4 or len(p[0]) != 2:
        return
    f, u = p[-1]
    if not f >= u > s > 1 or p[u - 1][1] > 1:
        return
    units = program(p[:-1], s)
    if not units:
        return
    pos = {v.at: i for i, v in enumerate(units, 2)}
    if u not in pos or f not in pos:
        return
    # Ignore the inside of a fan. Its action is external to [u,n).
    q = (
        ((0, 0),)
        + tuple((pos.get(c.low, 0), c.high) if c.high != s else (0, 0) for c in units)
        + ((pos[f], pos[u]),)
    )
    if t := reach(q):
        return Limit(s, units, t.fixed != EPS)


class Index(NamedTuple):
    marked: tuple
    whole: tuple


@lru_cache(4096)
def index(p: Row, s=2):
    if not (t := analyze(p, s)):
        return
    y = t.opened(p, BASE)
    if y <= BASE:
        return
    c = lift(o.read_standard(y), o.read_standard(BASE))
    if o.cmp(c[-1:], KAPPA) <= 0:
        return
    w, blocks = word(t.units, s, BASE)
    old = read(w, blocks, s, BASE, cold=not p[s - 1][1])
    if (old.both if p[s - 1][0] else old.mark) >= y:
        return
    v = (
        c
        if all(f for f, g in p[s - 1 : -1])
        else lift(o.read_standard(t.opened(p, BASE, True)), o.read_standard(BASE))
    )
    return Index(c, v)


def projected(c, x):
    base = o.read_standard(x)
    for term in c:
        base = o.collapse(base, (term,), 1, EPS, verify=True)
    return o.encode(base)


def solve(p: Row, reader=None):
    if len(p) < 4 or len(p[0]) != 2 or p[-1][0] < p[-1][1] or p[-1][1] <= 2:
        return
    for s in range(2, p[-1][1]):
        if not (z := index(p, s)):
            continue
        if s == 2:
            n = x = p[:1]
        elif reader and (v := reader(p[: s - 1])) and v[1]:
            n, x = v
        else:
            continue
        c, w = z
        if c != w and o.cmp(o.eps(w)[0].body, o.relocate(c[-1:], 1, 2)) >= 0:
            continue
        y = projected(c, x)
        return times(n, y), y


if __name__ == "__main__":
    import sys
    from free_solver import read_prefix

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    if z := solve(p, read_prefix):
        print("N", fmt(z[0]))
        print("X", fmt(z[1]))
    else:
        print("OUTSIDE")
