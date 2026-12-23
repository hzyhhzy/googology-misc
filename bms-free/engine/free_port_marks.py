"""First-column projection for entire fans read by a low pointer program."""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from arithmetic import plus, log_head, times_power
from free_bms import Row, parse, fmt, validate
from free_activity import last
from free_fan import o, KAPPA
from free_open import E, finish
from free_open_high import lift
from free_port import Answer, ONE, scale
from free_port_word import split, factor, PULSE, advance
from words import EMPTY, join, copies, letter, eliminate


class Data(NamedTuple):
    head: Row
    mark: Row
    both: Row
    floor: Row


def primed(p, s):
    """A low prefix makes the head reach the base before any local high cut."""
    if p[s - 1][1]:
        return True
    r = s
    for i, (f, g) in enumerate(p[s:], s + 1):
        if g > 1:
            break
        if s <= f <= r:
            if g == 1:
                return True
            r = i
    return False


@lru_cache(8192)
def program(p, s=2):
    if not 1 < s <= len(p) or max(p[s - 1]) > 1 or not primed(p, s):
        return
    # Only the parser needs a positive high edge at s.
    a = p[: s - 1] + ((1, 1),) + tuple((f or 1, g) for f, g in p[s:])
    u = split(a, s)
    if u is None:
        return
    return tuple(z._replace(low=p[z.at - 1][0]) for z in u)


def word(u, s, d, w=EMPTY):
    """Keep a possible trailing word of low commands before eliminating addresses."""
    blocks = {}
    for i, f, g, t in reversed(u):
        if g == s:
            if f == s:
                token = letter(PULSE, 2)
            else:
                blocks[-i] = (t, f)
                token = letter(-i, 2)
        elif not f:
            token = EMPTY
        else:
            token = copies(letter(f, 2), d if g == 1 else ONE)
        w = eliminate(join(token, w), i)
    return w, blocks


def read(w, blocks, s, d, *, cold=False):
    def play(a, u):
        x, m, z, h = a
        if u is EMPTY:
            return a
        if u.kind == "join":
            return play(play(a, u.left), u.right)
        if u.kind == "letter":
            b = next(iter(u.counts))
            if b == 1:
                return Data(x, plus(m, ONE), plus(z, ONE), h)
            if b == s:
                return Data(times_power(x, ONE), times_power(m, ONE), times_power(z, ONE), h)
            if b == PULSE:
                y = advance(h, ONE)
                return Data(y, times_power(m, y), times_power(z, y), y)
            t, f = blocks[b]
            v = factor(t, d, h)
            m = times_power(z if f else m, v)
            return Data(x, m, plus(z, m), h)
        assert u.kind == "power"
        c = u.counts
        e, l = c.get(PULSE, ()), c.get(s, ())
        y = advance(h, e) if e else h
        xn = y if e else times_power(x, l)
        slots = [k for k in c if k in blocks]
        starts = any(blocks[k][1] for k in slots)
        if not (m or starts or 1 in c):
            return Data(xn, (), xn, y)
        if not slots and not l and not e:
            return Data(x, plus(m, c[1]), plus(z, c[1]), h)
        cost = y if e else l
        for k in slots:
            v = factor(blocks[k][0], d, h)
            if not e or v >= y:
                cost = max(cost, times_power(v, log_head(c[k])))
        seed = max(m, x if starts else (), u.left.counts.get(1, ()))
        mn = times_power(seed, cost)
        zn = max(xn, mn) if l or e else plus(z, mn)
        return Data(xn, mn, zn, y)

    # The fourth component is max(d,e(x)). Before x reaches d the only
    # possible actions are ordinary marks and low replays.
    initial = ONE if cold else d
    return play(Data(initial, (), initial, d), w)


@lru_cache(4096)
def evaluate(p, s=2, d=E):
    u = program(p, s)
    if u is None:
        return
    w, blocks = word(u, s, d)
    return read(w, blocks, s, d, cold=not p[s - 1][1])


def red(p, s=2, x=None):
    if s == 2:
        x = ONE
    if not x or not (v := evaluate(p, s)):
        return
    m = v.both if p[s - 1][0] else v.mark
    return finish(lift(o.read_standard(m)), o.read_standard(x))


def full(p, s):
    """Opening a blank and opening a low return to 1 give the same origin."""
    return p[: s - 1] + tuple((f or 1, g) for f, g in p[s - 1 :])


def bound(p, s, y):
    if last(p) != len(p):
        return False
    a = o.read_standard(y)
    if a != o.eps(a):
        return False
    t = a[0].body[-1:]
    if o.cmp(t, KAPPA) <= 0:
        return False
    w = lift(o.read_standard(evaluate(full(p, s), s).both))
    b = o.eps(w)[0].body
    return o.cmp(b, o.relocate(t, 1, 2)) < 0


def solve(p, s=2, n=None, x=None):
    if s == 2:
        n = x = ONE
    if n and x and (y := red(p, s, x)) and y > x:
        if y == red(full(p, s), s, x) or bound(p, s, y):
            return Answer(scale(n, x, y), y)


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    y = red(p)
    z = solve(p)
    print("X", fmt(y) if y else "OUTSIDE")
    print("N", fmt(z.n) if z else "UNKNOWN")
