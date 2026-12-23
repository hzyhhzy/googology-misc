"""Subscripts below (omega^omega)^2, arbitrary two-row parent tables.

See free-double.zh-CN.md. None denotes a projection reaching the cutoff.
For the shared mixed-colour calculation use the reader from free_blocks.
"""

from __future__ import annotations
from functools import lru_cache

import free_cnf as cnf
from free_bms import Row, parse, fmt, validate
from free_blocks import packet_cost, step, series
from free_decide import opened
from free_finite import feedback
from free_frontier import earliest
from free_omega_towers import Index, ONE, OMEGA, add, encode, epsilon, mul_power, strict_index, show
from free_polynomial import isolated, unseal

TWICE = cnf.add(cnf.OMEGA, cnf.OMEGA)
NU = cnf.omega(cnf.OMEGA)
CAP = cnf.omega(TWICE)
LIMIT = epsilon(Index(value=CAP))
TEST = add(add(OMEGA, OMEGA), ONE)
LARGE = add(OMEGA, OMEGA)


def subscript(x):
    return strict_index(x).value


def cover(x):
    """Round the epsilon subscript up to a left multiple of NU."""
    if x[0][0].kind == 1 and x == epsilon(x[0][0].index):
        b = x[0][0].index.value
        if b and b[-1][0] >= cnf.OMEGA:
            return b
    return cnf.add(subscript(x), NU)


def small_weight(v):
    """Convert a symbolic ordinal below omega*2, retaining its parameters."""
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
    if term >= TWICE:
        return None
    return epsilon(Index(value=cnf.add(b, cnf.omega(term))))


@lru_cache(50000)
def root(p, weights, seed=ONE, t=1):
    assert p and p[0] == (0, 0) and weights[0] == ONE
    if len(p) == 1:
        return seed
    x = root(p[:-1], weights[:-1], seed, t)
    if x is None or earliest(p, len(p) - 1) != (1, 1):
        return x
    return action(p, weights, seed, t, x)[0]


def nonlocal_step(p, weights, t, x):
    """First growing cut in the stripped table, but not at its first low cell."""
    if weights[-1] != ONE:
        return None
    u = packet_cost(p, weights, TEST, active, t)
    if u is None:
        return None
    i = max(cnf.add(subscript(x), NU), cover(u))
    d = epsilon(Index(value=i))
    assert x < d and u <= d < LIMIT
    value = packet_cost(p, weights, d, active, t)
    target = mul_power(d, OMEGA)
    assert value is None or value >= target, (
        fmt(p),
        weights,
        show(x),
        show(u),
        show(d),
        show(value),
    )
    return d if value == target else None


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
    if r == 2:
        v, u = unseal(p, weights, a)
        y = root(v, u, seed, t)
    elif (f, g) != (a, 0):
        y = nonlocal_step(p, weights, t, x)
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
    print(">= epsilon_(omega^(omega*2))" if y is None else fmt(y) if y else "0")
