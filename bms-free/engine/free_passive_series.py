"""A passive high return whose terms repeat a second high return.

See free-passive-series.zh-CN.md. Two projections on strictly specified
tables suffice. No ordinal search or extrapolation from terms is used.
"""

from __future__ import annotations
from typing import NamedTuple

from arithmetic import exp_omega, times_power, translate
from free_activity import last
from free_bms import Row, fmt, parse, validate
from free_projection import projection
from parents import diagonal

ONE = diagonal(2, 1)
OMEGA = exp_omega(ONE)


class Series(NamedTuple):
    prefix: Row
    s: int
    b: int
    exponent: Row


def split(p: Row):
    if len(p) < 5 or len(p[0]) != 2 or p[-1][0]:
        return
    u = p[-1][1]
    if u < 3:
        return
    if u == len(p) - 1:
        t = p[:-1]
        b = t[-1][1]
        e = OMEGA
    else:
        b = u
        t = p
        e = None
    k = len(t)
    while k and t[k - 1] == (0, b):
        k -= 1
    if e is None:
        e = ONE * (len(t) - k)
    t = t[:k]
    if not 3 <= b < len(t) or t[b - 1][1] != 1:
        return
    sites = {g for _, g in t[b:] if 1 < g < b}
    if len(sites) != 1:
        return
    s = next(iter(sites))
    if t[s - 1][1] != 1 or t[b - 1][0] not in (0, 1, s):
        return
    refs = {a for c in t for a in c if a > 1} | {b}
    if any(not t[a - 1][1] for a in refs):
        return
    if any(1 < a < s for c in t[s - 1 : b - 1] for a in c):
        return
    for i, (f, g) in enumerate(t[b:], b + 1):
        if 0 < f < b or (g == s and (f or i in refs)):
            return
    if last(t + ((0, b),)) > len(t):
        return
    return Series(t, s, b, e)


class Marked(NamedTuple):
    p: Row
    d: frozenset[int]
    signals: frozenset[int]


def opened(t: Row, s: int, x: Row, start: int, stop: int):
    """Open high returns to 1 and retain a D after each such packet.

    External targets are detached. In the suffix signals stand for
    otherwise unreferenced columns (0,s).
    """
    out = []
    addr = {}
    marks = set()
    signals = set()
    for i, (f, g) in enumerate(t[start - 1 : stop], start):
        a = len(out) + 1
        if g == s and start > s:
            signals.add(a)
        out.append((addr.get(f, 0), addr.get(g, 0)))
        if g == 1:
            out.extend(translate(x[1:], a - 1))
            out.append((0, 0))
            marks.add(len(out))
        addr[i] = a
    return Marked(tuple(out), frozenset(marks), frozenset(signals))


class Answer(NamedTuple):
    n: Row
    x: Row
    width: Row
    power: Row


def value(width, e):
    return exp_omega(exp_omega(times_power(width, e)))


def solve(p: Row, read=None):
    if not (v := split(p)):
        return
    t, s, b, e = v
    if read is None:
        from free_solver import read_prefix

        read = read_prefix
    a = read(t)
    if not a or not a[1]:
        return
    n, x = a
    w = opened(t, s, x, b, len(t))
    r = projection(w.p, w.signals)
    if not r or projection(w.p, {i for i, (f, _) in enumerate(w.p, 1) if not f}) != r:
        return
    u = opened(t, s, x, s, b - 1)
    d = projection(u.p, u.d)
    if not d or d > exp_omega(r) or n > value(r, ()):
        return
    return Answer(value(r, e), x, r, e)


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    if v := solve(p):
        print("power", fmt(v.power))
        print("signals", fmt(v.width))
        print("X", fmt(v.x))
        print("N", fmt(v.n))
    else:
        print("OUTSIDE")
