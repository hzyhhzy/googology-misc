"""High cuts at a root and at a sequence of its children, with low returns.

The scan after opening column one uses a second opening for the root.
The second set of end markers counts only the replays of non-root colours.
See free-anchored.zh-CN.md.
"""

from __future__ import annotations

from functools import lru_cache

from free_activity import last
from free_bms import Row, fmt, parse, validate
from free_fan import o, KAPPA
from free_horizon import Bound, LogSweep, advance, bigger, floor
from free_open import E, finish
from free_open_high import difference, lift
from free_port import Answer, ONE, scale
from free_port_marks import Data


@lru_cache(16384)
def accepts(p, s=2):
    if not 1 < s <= len(p) or p[s - 1] not in ((0, 1), (1, 1)):
        return False
    pivots = set()
    live = None
    for i, (f, g) in enumerate(p[s:], s + 1):
        if f not in (0, 1, s) and f not in pivots:
            return False
        if g == s:
            live = i
            pivots.add(i)
        elif g == live:
            if f not in (0, 1, s, live):
                return False
        elif g <= 1:
            if f not in (0, 1, s, live):
                live = None
        else:
            return False
    return True


def greater(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return bigger(a, b)


def shifted(a, b):
    return a.add(b) if a is not None else None


def scan(p, s, d, *, markers=False, y=None, active=False):
    """Yield log relative M or D counts in the second opening.

    M uses the formal regular weight. D uses x itself or the open
    endpoint y. A terminal high edge to s does not include its final D.
    """
    if markers:
        v = Bound(o.log(y), not active)
        base = floor(y) if active else Bound(o.eps(y))
    else:
        v = base = Bound(KAPPA)

    regs = LogSweep()
    b = None
    local = None

    def push(i, j, a, keep=False):
        inc = regs.enter(i, j, a)
        if not keep:
            del regs.regs[i]
        return inc

    for i, (f, g) in enumerate(p[s:], s + 1):
        if g == s:
            b = i
            r = v
            core = base
            local = Bound() if markers else None
            a = f if f > s else int(f == s and not markers)
            inc = push(i, a, v, True)
            if markers:
                push(-i, 1, Bound())
            yield inc
        elif g <= 1:
            u = d if g else o.ONE
            if f == b:
                r = r.add(Bound(u))
                local = shifted(local, Bound(u))
            elif f == s and not markers:
                local = greater(local, Bound(o.log(u)))
            a = f if f > s else int(f == s and not markers)
            yield push(i, a, Bound(o.log(u)))
        elif f == b:
            assert g == b
            if markers:
                core = advance(core, Bound(KAPPA))
            else:
                index = o.add(core.value[0].body, o.regular(2))
                core = Bound((o._term(1, index),))
            r = core
            local = shifted(local, core)
            yield push(i, b, core)
        else:
            assert g == b
            if f == s and not markers:
                local = greater(local, r)
            local = shifted(local, Bound(o.ONE))
            yield push(i, 1, local) if local is not None else None


@lru_cache(8192)
def end_cost(p, s, d, y, active):
    inc = tuple(scan(p, s, d, markers=True, y=y, active=active))[-1]
    assert inc is not None
    return inc.exp().value


@lru_cache(8192)
def evaluate(p, s=2, d=E):
    """Three projections of the first opening. All results use standard tables."""
    if not accepts(p, s):
        return
    x = z = a = o.read_standard(d)
    assert a == o.eps(a)
    c = ()
    for i, ((f, g), inc) in enumerate(zip(p[s:], scan(p, s, a)), s + 1):
        m = inc.exp().value if inc is not None else ()
        if o.level(m):
            y = o.collapse(x, m, 1, o.ONE, verify=True)
        else:
            y = o.mul(x, m)
        if g <= 1 and f <= s:
            weight = a if g else o.ONE
            if f == 1:
                c = o.add(c, weight)
                z = o.add(z, weight)
            elif f == s:
                c = o.mul(c, weight)
                z = o.mul(z, weight)
        elif g == s and f <= s:
            if f == s:
                c = o.mul(c, y)
                z = o.maximum(y, c)
            else:
                c = o.mul(o.maximum(c, x) if f else c, o.ONE)
                z = o.add(z, c)
        else:
            if f == 1 and g > s:
                c = o.maximum(c, x)
            if c:
                h = end_cost(p[:i], s, a, y, y != x)
                if y != x:
                    w = difference(o.log(x), o.log(y))
                    h = o.maximum(w, h)
                elif g == s:
                    h = o.add(h, o.ONE)
                c = o.mul(c, h)
            z = o.maximum(c, y) if y != x else o.add(z, c)
        x = y
    return Data(o.encode(x), o.encode(c), o.encode(z), o.encode(o.eps(x)))


def red(p, s=2, x=None):
    if s == 2:
        x = ONE
    if x and (v := evaluate(p, s)):
        n = v.both if p[s - 1][0] else v.mark
        return finish(lift(o.read_standard(n)), o.read_standard(x))


def solve(p, s=2, n=None, x=None):
    if s == 2:
        n = x = ONE
    if not n or not x or not (y := red(p, s, x)) or y == x:
        return
    if not all(f for f, g in p[s - 1 :]):
        q = p[: s - 1] + tuple((f or 1, g) for f, g in p[s - 1 :])
        if red(q, s, x) != y:
            if last(p) != len(p):
                return
            z = o.read_standard(y)
            if z != o.eps(z):
                return
            t = z[0].body[-1:]
            if o.cmp(t, KAPPA) <= 0:
                return
            w = lift(o.read_standard(evaluate(q, s).both))
            if o.cmp(o.eps(w)[0].body, o.relocate(t, 1, 2)) >= 0:
                return
    return Answer(scale(n, x, y), y)


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    a = red(p)
    b = solve(p)
    print("X", fmt(a) if a else "OUTSIDE")
    print("N", fmt(b.n) if b else "UNKNOWN")
