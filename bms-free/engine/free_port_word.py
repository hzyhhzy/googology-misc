"""Positive two-row inputs with entire fans repeated by low pointers.

A high cut back to a block head remains a high cut after opening the
outer root.  It must not be replaced with an additional low replay.
See free-port-word.zh-CN.md.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, fmt, parse, validate
from arithmetic import log_head, times_power
from free_fan import KAPPA, o
from free_open import E, finish
from free_open_high import lift
from free_port import ONE, Answer, scale
from free_weighted import cells, scan
from words import EMPTY, copies, eliminate, join, length, letter, repeat


class Unit(NamedTuple):
    at: int
    low: int
    high: int
    body: Row = ()


@lru_cache(8192)
def split(p: Row, s=2):
    """Original addresses, except for the positive internal body of a fan."""
    if not 1 < s <= len(p) or p[s - 1] != (1, 1):
        return
    last = {g: i for i, (_, g) in enumerate(p, 1) if g > s}
    available = {1, s}
    units = []
    i = s + 1
    while i <= len(p):
        f, g = p[i - 1]
        if f not in available:
            return
        if g == s and f == 1:
            # All high pointers to i must be in this fan. A further low
            # pointer to its interior forces all intervening cells inside.
            end = last.get(i, i)
            for j in range(end + 1, len(p) + 1):
                if i < p[j - 1][0] <= end:
                    end = j
            body = p[i:end]
            if any(a < i or b not in (0, 1, i) for a, b in body):
                return
            units.append(
                Unit(i, f, s, tuple((a - i + 1, 2 if b == 1 else int(bool(b))) for a, b in body))
            )
            available.add(i)
            i = end + 1
        elif g <= 1 or (g == s and f == s):
            units.append(Unit(i, f, g))
            available.add(i)
            i += 1
        else:
            return
    return tuple(units)


@lru_cache(4096)
def factor(body: Row, d: Row, core: Row):
    """x theta is the fan's head count at x=core.  Code 2 means weight d."""
    if not body:
        return ONE
    p = ONE + tuple((a, int(b == 1)) for a, b in body)
    weights = {i: d for i, (_, g) in enumerate(body, 2) if g == 2}
    weights[1] = core
    y = scan(cells(p, weights))[1]
    return scale(ONE, core, y)


PULSE = -1


def advance(core, count):
    """The pulse count is below the first epsilon strictly above the original d."""
    c = o.read_standard(core)
    assert c == o.eps(c)
    index = c[0].body
    for a in o.read_standard(count):
        index = o.add(index, o.mul(KAPPA, o.log((a,))))
    return o.encode((o._term(0, index),))


def charges(w, blocks, s, d):
    """Give an equivalent ordinary/low word for total length only."""
    low = letter(s, 2)

    @lru_cache(None)
    def fixed(u, core):
        # With no pulse the initial epsilon floor cannot change. If
        # a whole power contains pulses, keep only cofinal large costs.
        if u is EMPTY:
            return u
        if u.kind == "letter":
            label = next(iter(u.counts))
            if label not in blocks:
                return u
            return copies(low, factor(blocks[label], d, core))
        if u.kind == "join":
            return join(fixed(u.left, core), fixed(u.right, core))
        return repeat(fixed(u.left, core), u.power)

    @lru_cache(None)
    def read(u, core):
        if PULSE not in u.counts:
            return fixed(u, core), core
        if u.kind == "join":
            a, mid = read(u.left, core)
            b, end = read(u.right, mid)
            return join(a, b), end
        end = advance(core, u.counts[PULSE])
        cost = end
        if u.kind == "power":
            for label, n in u.counts.items():
                if label in blocks:
                    v = factor(blocks[label], d, core)
                    if v >= end:
                        # n is principal; fluctuations below 'end' are absorbed.
                        cost = max(cost, times_power(v, log_head(n)))
        return copies(low, cost), end

    return read(w, d)[0]


def opened(program, s=2, d=E, *, cold=False):
    """Exact total after opening all outer high parents at epsilon d."""
    w = EMPTY
    blocks = {}
    for i, f, g, t in reversed(program):
        if g == s:
            if f == s:
                token = letter(PULSE, 2)
            else:
                blocks[-i] = t
                token = letter(-i, 2)
        else:
            token = copies(letter(0 if f == 1 else f, 2), d if g == 1 else ONE)
        w = eliminate(join(token, w), i)
    v = charges(w, blocks, s, d)
    return length(eliminate(join(copies(letter(0, 2), ONE if cold else d), v), s))


def red(p: Row, s=2, x=None):
    if s == 2:
        x = ONE
    program = split(p, s)
    if not x or program is None:
        return
    return finish(lift(o.read_standard(opened(program, s))), o.read_standard(x))


def solve(p: Row, s=2, n=None, x=None):
    if s == 2:
        n = x = ONE
    if n and x and (y := red(p, s, x)):
        return Answer(scale(n, x, y), y)


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    z = solve(p)
    print(fmt(z.n) if z else "OUTSIDE")
