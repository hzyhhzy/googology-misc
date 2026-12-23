"""Subscripts below omega^(omega^omega), arbitrary two-row parent tables.

See free-call-counts.zh-CN.md. None denotes a projection reaching the cutoff.
For the shared mixed-colour calculation use the reader from free_blocks.
"""

from __future__ import annotations
from functools import lru_cache

import free_cnf as cnf
from free_bms import Row, parse, fmt, validate
from free_blocks import packet_cost, step, series
from free_decide import opened, _single
from free_omega_towers import omega
from free_second_cut import increment, cover, subscript
from free_finite import feedback
from free_frontier import earliest
from free_omega_towers import Index, ONE, OMEGA, add, encode, epsilon, mul_power, strict_index, show
from free_polynomial import isolated, unseal

NU = cnf.omega(cnf.OMEGA)
CAP = cnf.omega(NU)
LIMIT = epsilon(Index(value=CAP))
LARGE = omega(OMEGA)
GAP = omega(LARGE)
TEST = add(LARGE, ONE)


def small_weight(v):
    """Pass a pure ordinal from the value calculation to an epsilon subscript."""
    assert v < LARGE
    return tuple((small_weight(p.base), b) for p, b in v)


def jump(first, trial, repetitions=None):
    b = subscript(first)
    r = cnf.add(b, cnf.ONE)
    z = trial(epsilon(Index(value=b)))
    assert z is not None, (show(first), b)
    j = subscript(z)
    assert j >= r and (repetitions is None or j > r), (show(first), show(z), r)
    if j == r:
        return epsilon(Index(value=b))
    e = Index(value=r).increase_degree(Index(value=j))
    term = cnf.add(e, cnf.ONE if repetitions is None else repetitions)
    if term >= NU:
        return None
    return epsilon(Index(value=cnf.add(b, cnf.omega(term))))


@lru_cache(50000)
def seed_shift(p, weights, t, baseline):
    """Read the offset of the strict output subscript as the seed varies."""
    z = epsilon(Index(value=baseline))
    x = root(p[:-1], weights[:-1], z, t)
    trial = action(p, weights, z, t, x)[0]
    assert trial is not None
    return increment(cnf.add(baseline, cnf.ONE), subscript(trial))


@lru_cache(50000)
def root(p, weights, seed=ONE, t=1):
    assert p and p[0] == (0, 0) and weights[0] == ONE
    if len(p) == 1:
        return seed
    x = root(p[:-1], weights[:-1], seed, t)
    if x is None or earliest(p, len(p) - 1) != (1, 1):
        return x
    if seed != ONE and p[-1] != (1, 0) and (p[-1][1] == 1 or feedback(p)):
        base = root(p, weights, ONE, t)
        if base is None:
            return None
        b = subscript(base)
        d = seed_shift(p, weights, t, b)
        index = max(b, cnf.add(subscript(seed), d))
        return epsilon(Index(value=cnf.predecessor(index)))
    return action(p, weights, seed, t, x)[0]


def calls(p, weights, t, a, b, track):
    """Open the two outer addresses on [b,n) and read a single period.

    L counts low calls to a, D counts high calls, G detects a high call
    whose low parent can enter a previous internal location.  The last
    two are immaterial if activity is confined to the first colour of Q.
    """
    addr = [0] * b
    r = []
    w = []
    low = set()
    ends = set()
    gaps = set()
    for j in range(b, len(p)):
        f, g = p[j - 1]
        k = len(r) + 1
        addr.append(k)
        r.append((addr[f], addr[g]))
        w.append(weights[j - 1])
        if f == a:
            low.add(k)
        if g == 1:
            r.append((k, 0))
            w.append(OMEGA)
        elif g == a:
            # At each of the omega^omega letters one gap marker.
            r.extend(((0, 0), (k, 0), (0, 0)))
            w.extend((ONE, OMEGA, ONE))
            gaps.add(k + 1)
            ends.add(k + 3)

    def count(m):
        return series(tuple(r), tuple(w), frozenset(m), active, t)

    u = count(low)
    assert u is None or u, (p, a, b)
    if u is None or u >= LARGE:
        return None
    h = u
    if track and ends:
        z = count(ends)
        if z is None or z >= LARGE:
            return None
        g = count(gaps)
        if g is None or g >= GAP:
            return None
        h = max(h, z)
    v = small_weight(weights[-1])

    def total(k):
        return cnf.mul_power(small_weight(k), v)

    return total(u), total(h)


def period_step(p, weights, t, x, a, seed):
    """Current terminal is not the first low cut after removing position one."""
    f, g = p[-1]
    if g == a:
        return None
    r = tuple((max(i - a, 0), max(j - a, 0)) for i, j in p[a:])
    k, row = earliest(r, len(r) - 1)
    b = k + a
    if row == 2:
        h, m = unseal(p, weights, b)
        return root(h, m, seed, t)
    if (f, g) != (b, 0) or weights[-1] >= OMEGA:
        return None
    q = opened(p)
    other = frozenset(i for i in q.marks if i >= a)
    track = bool(q.packets & _single(q.table, other))
    counts = calls(p, weights, t, a, b, track)
    if counts is None:
        return None
    low, all_calls = counts
    u = packet_cost(p, weights, TEST, active, t)
    if u is None:
        return None
    v, w = isolated(p, weights, a)
    r = Index(value=cnf.add(subscript(x), cnf.ONE))

    def degree(table):
        y = root(table, w, epsilon(Index(value=subscript(x))), t)
        assert y is not None and strict_index(y) > r, (
            p,
            a,
            b,
            track,
            table,
            show(x),
            show(y) if y else None,
        )
        return r.increase_degree(strict_index(y))

    e = degree(v)
    if low == all_calls or v[1][0] == 0:
        power = cnf.add(e, all_calls)
    else:
        v0 = (v[0], (0, v[1][1])) + v[2:]
        power = max(cnf.add(e, low), cnf.add(degree(v0), all_calls))
    jump = cnf.omega(power)
    j = max(cnf.add(subscript(x), jump), cover(u, jump))
    return epsilon(Index(value=j))


def action(p, weights, seed, t, x):
    f, g = p[-1]
    if (f, g) == (1, 0):
        v = weights[-1]
        return (mul_power(x, v) if x is not None else None), v
    if g == 1:
        assert f
        if x is None:
            return None, None
        q = p[:-1] + ((f, 0),)

        def pulse(z):
            return root(q, weights[:-1] + (z,), seed, t)

        first = pulse(TEST)
        if first is None:
            return None, None
        y = jump(first, lambda z: pulse(add(z, ONE)))
        return y, y
    q = opened(p)
    if not feedback(p):
        w = step(q.table, weights[1:], q.marks, active, t)
        if w is None:
            return None, None
        return (mul_power(x, w) if x is not None else None), w
    if x is None or weights[-1] >= LARGE:
        return None, None
    a, r = earliest(q.table, len(q.table) - 1)
    a += 1
    if r == 2 and g == a and f <= 1:
        # The seam always points to the exterior (or nowhere). Each
        # copy acts independently, including its changed first low cell.
        variant = p[: a - 1] + ((f, p[a - 1][1]),) + p[a:]
        v, u = isolated(variant, weights, a)
        first = root(v, u, x, t)
        if first is None:
            return None, None
        y = jump(first, lambda z: root(v, u, z, t), cnf.ONE)
    elif r == 2:
        v, u = unseal(p, weights, a)
        y = root(v, u, seed, t)
    elif (f, g) != (a, 0):
        y = period_step(p, weights, t, x, a, seed)
    else:
        v, u = isolated(p, weights, a)
        first = root(v, u, x, t)
        if first is None:
            return None, None
        y = jump(first, lambda z: root(v, u, z, t), small_weight(weights[-1]))
    return y, y


def active(p, weights, t):
    x = root(p[:-1], weights[:-1], ONE, t)
    return action(p, weights, ONE, t, x)


active.cutoff = LIMIT


def projection(p: Row, marks, b=0):
    if p and validate(p) != 2:
        raise ValueError("expected a two-row table")
    if not 0 <= b <= len(p):
        raise ValueError("bad boundary")
    m = frozenset(marks)
    if any(i < 1 or i > len(p) or p[i - 1][0] for i in m):
        raise ValueError("marks must select low zeros")
    y = series(p, (ONE,) * len(p), m, active, 1, b)
    assert y is None or y < LIMIT
    return None if y is None else encode(y)


def normalize(p: Row):
    return projection(p, (i for i, c in enumerate(p, 1) if not c[0]))


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--marks", nargs="+", type=int)
    cli.add_argument("--boundary", type=int, default=0)
    a = cli.parse_args()
    p = parse(" ".join(a.columns))
    m = a.marks if a.marks is not None else {i for i, c in enumerate(p, 1) if not c[0]}
    y = projection(p, m, a.boundary)
    print(">= epsilon_(omega^(omega^omega))" if y is None else fmt(y) if y else "0")
