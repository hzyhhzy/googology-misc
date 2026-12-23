"""A final high cut with its low pointer entering an earlier unit.

The opening has one root plus three kinds of units, as in free_port_marks.
An active low path makes the final head cofinal.  See free-port-cross.zh-CN.md.
"""

from __future__ import annotations

from functools import lru_cache

from arithmetic import times, times_power
from free_bms import Row, fmt, parse, validate
from free_fan import o, KAPPA
from free_open import E, finish
from free_open_high import lift
from free_port import Answer, ONE, scale
from free_port_marks import Data, program, evaluate, full
from free_port_word import factor


@lru_cache(8192)
def suffix(p: Row, s=2):
    """Units replayed through the leftmost triggered address, when active."""
    if not p or p[-1][1] != s or p[-1][0] <= s:
        return
    u = program(p[:-1], s)
    a = p[-1][0]
    if not u or not any(v.at == a for v in u):
        return
    for i, f, g, _ in reversed(u):
        if i < a:
            break
        if g <= 1 and s < f < a:
            a = f
    units = tuple(v for v in u if v.at >= a)
    if any(v.low == s for v in units):
        return units


@lru_cache(4096)
def opened(p: Row, s=2, d=E):
    if not (u := suffix(p, s)):
        return
    old = evaluate(p[:-1], s, d)
    high = any(g == s and f == s for _, f, g, _ in u)
    delta = o.mul(KAPPA, KAPPA) if high else KAPPA
    index = o.read_standard(old.floor)[0].body
    y = o.encode((o._term(0, o.add(index, delta)),))
    if not old.mark:
        return Data(y, (), y, y)
    cost = y
    for _, f, g, t in u:
        if g == s and f != s:
            cost = max(cost, times(factor(t, d, old.floor), y))
    m = times_power(old.mark, cost)
    return Data(y, m, m, y)


def positive(p: Row, s=2):
    """After opening, all outer blanks have the same origin as low target 1."""
    return full(p, s)


def red(p: Row, s=2, x=None):
    if s == 2:
        x = ONE
    if x and (v := opened(p, s)):
        w = v.both if p[s - 1][0] else v.mark
        return finish(lift(o.read_standard(w)), o.read_standard(x))


def solve(p: Row, s=2, n=None, x=None):
    if s == 2:
        n = x = ONE
    if not n or not x or not (y := red(p, s, x)):
        return
    if all(f for f, _ in p[s - 1 :]) or y == red(positive(p, s), s, x):
        return Answer(scale(n, x, y), y)
    a = o.read_standard(y)
    if y <= x or a != o.eps(a):
        return
    t = a[0].body[-1:]
    if o.cmp(t, KAPPA) <= 0:
        return
    w = lift(o.read_standard(opened(positive(p, s), s).both))
    if o.cmp(o.eps(w)[0].body, o.relocate(t, 1, 2)) < 0:
        return Answer(scale(n, x, y), y)


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    a = solve(p)
    print(fmt(a.n) if a else "OUTSIDE")
