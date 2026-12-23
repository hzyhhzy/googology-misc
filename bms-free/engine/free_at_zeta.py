"""Three-way comparison of any two-row projection with zeta_0.

See free-at-zeta.zh-CN.md. The cofinal upper-bound test is independent
of all private weights below the cutoff, so each can be replaced by one.
"""

from __future__ import annotations
from functools import lru_cache

from free_bms import Row, parse, fmt, validate
from free_frontier import earliest
from free_decide import opened, passive, _flags, _single
from free_finite import FIRST, feedback, effective, mixed
from free_polynomial import isolated, unseal
from free_omega_towers import ONE
import free_zeta as z

LIMIT = z.LIMIT
LOW, EQ, HIGH = -1, 0, 1


def ones(p):
    return (ONE,) * len(p)


def small(p):
    return z.root(p, ones(p)) is not None


def regular(p):
    q = opened(p)
    return step(q.table, q.marks)


def composed(p, a):
    """Only called after the strict reader has ruled out LOW."""
    n = len(p)
    q = opened(p)
    other = frozenset(i for i in q.marks if i >= a)
    track = bool(q.packets & _single(q.table, other))
    r = tuple((max(i - a, 0), max(j - a, 0)) for i, j in p[a:])
    b, row = earliest(r, len(r) - 1)
    b += a
    t = ((0, 0),) + tuple((max(f - a + 1, 0), max(g - a + 1, 0)) for f, g in p[a:])
    hot = frozenset(i - a + 1 for i in range(a, n + 1) if p[i - 1][1] == 1)
    through = bool(hot & _flags(t, FIRST))
    # Equality belongs on the small side when no outer packet fires.
    large = through or first(t) == HIGH
    if row == 2 and not large:
        return first(unseal(p, ones(p), b)[0])
    d = opened(t)
    if large:
        if t[-1][1] == 1 or feedback(t):
            return HIGH
        if _single(d.table, d.marks) & {i - 1 for i in hot if i > 1}:
            return HIGH
        if regular(t) == HIGH:
            return HIGH
        if not track:
            return EQ
        if effective(t, frozenset()):
            return HIGH
        b = a + 1
    else:
        assert track, (p, t)
    if any(g == 1 for _, g in t):
        j, _, (ends, gaps, _) = mixed(t, ones(t), frozenset(), ONE)
        ix = 1
        glowing = set()
        for i, (_, g) in enumerate(t[1:], 2):
            if i in hot:
                glowing.add(ix)
            ix += 4 if g == 1 else 1
        if glowing & _single(j, ends | gaps):
            return HIGH
        if step(j, ends) == HIGH or (not large and step(j, gaps) == HIGH):
            return HIGH
    m = frozenset(i - a for i in range(a + 1, n + 1) if p[i - 1][0] == 1)
    if large and _single(d.table, m) & d.packets:
        v = isolated(p, ones(p), a)[0]
        if not small((v[0], (1, v[1][1])) + v[2:]):
            return HIGH
    if p[-1] != (a, a):
        j, _ = z.independent(p, ones(p), a, b, None if large else ONE)
        if first(j) == HIGH:
            return HIGH
    return EQ


@lru_cache(50000)
def first(p):
    """Whole first colour. Its last step may have increment zero."""
    if small(p):
        return LOW
    n = len(p)
    if earliest(p, n - 1) != (1, 1):
        return first(p[:-1])
    if not small(p[:-1]):
        return HIGH
    f, g = p[-1]
    if g == 1:
        return EQ if small(p[:-1] + ((f, 0),)) else HIGH
    if (f, g) == (1, 0):
        return HIGH
    if regular(p) == HIGH:
        return HIGH
    if not feedback(p):
        return EQ
    a, r = earliest(opened(p).table, n - 2)
    a += 1
    if r == 2:
        if g == a and f <= 1:
            return HIGH
        return first(unseal(p, ones(p), a)[0])
    if (f, g) == (a, 0):
        return HIGH
    return composed(p, a)


def band(p, m, b):
    """Any positive step following a value at the cutoff exceeds it."""
    for i in range(len(p), b, -1):
        selected = frozenset(j for j in m if j <= i)
        if _single(p[:i], selected):
            if z.series(p[: i - 1], ones(p[: i - 1]), selected - {i}, z.active, 1, b) is None:
                return HIGH
            return step(p[:i], selected)
    return LOW


@lru_cache(50000)
def step(p, m):
    if not m:
        return LOW
    n = len(p)
    f, g = p[-1]
    if not (f or g):
        return LOW
    if z.step(p, ones(p), m, z.active, 1) is not None:
        return LOW
    a, r = earliest(p, n - 1)
    start = a + int(r > 1)
    if a > 1:
        q = ((0, 0),) + tuple((i - a + 1 if i else 0, j - a + 1 if j else 0) for i, j in p[a:])
        s = frozenset(i - a + 1 for i in m if i >= start)
        return step(q, s)
    if r > 1:
        u = passive(p, m - FIRST)
        return band(u.table, u.marks, u.boundary)
    if (f, g) == (1, 0):
        return HIGH
    y = first(p)
    if m == FIRST:
        return y
    w = y if g == 1 or feedback(p) else regular(p)
    if w == HIGH or (1 in m and y == HIGH):
        return HIGH
    m0 = m - FIRST
    if z.series(p[:-1], ones(p[:-1]), m0 - {n}, z.active, 1) is None:
        return HIGH
    live = effective(p, m0)
    if live and y == HIGH:
        return HIGH
    q, _, (ends, gaps, orig) = mixed(p, ones(p), m0, ONE)
    if step(q, ends | orig | (gaps if live else frozenset())) == HIGH:
        return HIGH
    return EQ


def compare(p: Row, marks, b=0):
    """Return -1, 0, or +1 for the selected increment relative to zeta_0."""
    if p and validate(p) != 2:
        raise ValueError("expected a two-row table")
    if not 0 <= b <= len(p):
        raise ValueError("bad boundary")
    m = frozenset(marks)
    if any(i < 1 or i > len(p) or p[i - 1][0] for i in m):
        raise ValueError("marks must select low zeros")
    return band(p, m, b)


def projection(p: Row, marks, b=0):
    m = frozenset(marks)
    v = z.projection(p, m, b)
    if v is not None:
        return v
    return LIMIT if band(p, m, b) == EQ else None


def normalize(p: Row):
    return projection(p, {i for i, c in enumerate(p, 1) if not c[0]})


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    v = normalize(p)
    print("> zeta_0" if v is None else fmt(v))
