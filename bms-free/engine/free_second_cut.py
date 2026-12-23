"""Subscripts below omega^(omega^2), arbitrary two-row parent tables.

See free-second-cut.zh-CN.md. None denotes a projection reaching the cutoff.
For the shared mixed-colour calculation use the reader from free_blocks.
"""

from __future__ import annotations
from functools import lru_cache

import free_cnf as cnf
from free_bms import Row, parse, fmt, validate
from free_blocks import packet_cost, step, series
from free_decide import opened, _single
from free_omega_towers import natural, omega
from free_finite import feedback
from free_frontier import earliest
from free_omega_towers import Index, ONE, OMEGA, add, encode, epsilon, mul_power, strict_index, show
from free_polynomial import isolated, unseal

SQUARE = cnf.omega(natural(2))
CAP = cnf.omega(SQUARE)
LIMIT = epsilon(Index(value=CAP))
LARGE = omega(add(ONE, ONE))
TEST = add(LARGE, ONE)


def subscript(x):
    return strict_index(x).value


def cover(x, unit):
    """Round the epsilon subscript up to a left multiple of unit."""
    if x[0][0].kind == 1 and x == epsilon(x[0][0].index):
        b = x[0][0].index.value
        if b and b[-1][0] >= cnf.log(unit):
            return b
    return cnf.add(subscript(x), unit)


def small_weight(v):
    """Convert a symbolic ordinal below omega squared, retaining its parameters."""
    assert v < LARGE
    return tuple((cnf.ONE if a == OMEGA[0][0] else cnf.ZERO, b) for a, b in v)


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
    if term >= SQUARE:
        return None
    return epsilon(Index(value=cnf.add(b, cnf.omega(term))))


def increment(x, y):
    """The unique positive ordinal d with x+d=y, here x<y."""
    assert x < y
    for i, (e, c) in enumerate(y):
        if i == len(x) or e != x[i][0]:
            return y[i:]
        if c != x[i][1]:
            t, a = c
            k, b = x[i][1]
            assert t >= k
            coeff = tuple(u - v for u, v in zip(a, (0,) * (t - k) + b))
            while t and not coeff[0]:
                t -= 1
                coeff = coeff[1:]
            z = ((e, (t, coeff)),) + y[i + 1 :]
            assert cnf.add(x, z) == y
            return z
    raise AssertionError("empty increment")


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


def period_step(p, weights, t, x, a, seed):
    """Use the next cut after discarding the two external addresses 1, a."""
    f, g = p[-1]
    if g == a or weights[-1] != ONE:
        return None
    r = tuple((max(i - a, 0), max(j - a, 0)) for i, j in p[a:])
    k, row = earliest(r, len(r) - 1)
    b = k + a
    if row == 2:
        h, m = unseal(p, weights, b)
        return root(h, m, seed, t)
    if (f, g) != (b, 0):
        return None
    # Inspect one period. Apart from whole-root cuts the only permissible
    # later entrance through such a low call is at that very column, high.
    lo = hi = 0
    touched = False
    extra = False
    for j in range(b, len(p)):
        u, v = p[j - 1]
        if b <= u <= lo or b <= v < lo:
            return None
        if b <= u <= hi or b <= v <= hi:
            extra = True
        if u == a:
            if v or weights[j - 1] >= OMEGA:
                return None
            lo = j
            touched = True
        if v == a:
            if u > 1:
                extra = True
            hi = j
    assert touched, (fmt(p), a, b)
    if extra:
        q = opened(p)
        rest = frozenset(i for i in q.marks if i >= a)
        if q.packets & _single(q.table, rest):
            return None
    # A beginning at a acts on a new root. One more copy detects
    # the leading degree of its action on strict epsilon subscripts.
    q, w = isolated(p, weights, a)
    u = packet_cost(p, weights, TEST, active, t)
    if u is None:
        return None
    y = root(q, w, epsilon(Index(value=subscript(x))), t)
    if y is None:
        return None
    i = Index(value=cnf.add(subscript(x), cnf.ONE))
    z = strict_index(y)
    assert z > i, (fmt(p), a, b, show(x), show(y))
    jump = cnf.omega(cnf.add(i.increase_degree(z), cnf.OMEGA))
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
    print(">= epsilon_(omega^(omega^2))" if y is None else fmt(y) if y else "0")
