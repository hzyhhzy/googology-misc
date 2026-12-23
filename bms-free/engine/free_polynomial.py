"""Two-row ranks and selected increments below epsilon_(omega^omega).

See free-polynomial.zh-CN.md. Return None exactly at and beyond the
cutoff. The fixed-band and omega-squared routines remain available in
free_blocks.py as independent checks on the first-colour computation.
"""

from __future__ import annotations
from functools import lru_cache

from free_activity import last
from free_bms import Row, fmt, parse, validate
from free_box import Box
from free_blocks import series, step
from free_decide import opened
from free_finite import feedback
from free_frontier import earliest
from free_omega_towers import (
    BASE,
    ONE,
    OMEGA,
    add,
    encode,
    epsilon,
    lead,
    mul_power,
    show,
    strict_index,
)


def jump(first, trial, *, strict=False):
    """Recover the leading degree of the grade shift by one larger probe."""
    b = strict_index(first)
    r = b.move(1)
    z = trial(epsilon(b))
    assert z is not None, (show(first), b)
    j = strict_index(z)
    assert j >= r and (not strict or j > r), (show(first), show(z), r)
    if j == r:
        return epsilon(b)
    return epsilon(b.move(1, r.increase(j) + 1))


def unseal(p, weights, a):
    """A high-only entrance after erasing root calls. Box in the ORIGINAL table."""
    # a is the first position inherited above its low cell in the real table.
    # Earlier addresses may include several exterior targets.
    local = ((0, 0),) + tuple((max(u - a + 1, 0), max(v - a + 1, 0)) for u, v in p[a:])
    b = a + last(local) - 1
    target = max(v for _, v in p[b:] if a <= v <= b)
    transform = Box(p, target, b)
    result, _ = transform.run()
    out = list(weights[:b]) + [ONE]
    for k in range(b, len(p)):
        if p[k][1] == target:
            assert weights[k] == ONE and weights[target - 1] == ONE
            out.extend(weights[target - 1 : b])
            out.append(ONE)
        else:
            out.append(weights[k])
    assert len(out) == len(result)
    return result, tuple(out)


def isolated(p, weights, a):
    """One copy after keeping only address 1 and positions from a on."""

    def reduce(i):
        assert i <= 1 or i >= a
        return i if i <= 1 else i - a + 2

    q = ((0, 0),) + tuple((reduce(u), reduce(v)) for u, v in p[a - 1 : -1])
    return q, (ONE,) + weights[a - 1 : -1]


@lru_cache(50000)
def root(p, weights, seed=ONE, t=1):
    """First colour, with a prefix packet of the given principal length."""
    assert p and p[0] == (0, 0) and weights[0] == ONE
    if len(p) == 1:
        return seed
    x = root(p[:-1], weights[:-1], seed, t)
    if x is None or earliest(p, len(p) - 1) != (1, 1):
        return x
    return action(p, weights, seed, t, x)[0]


def action(p, weights, seed, t, x):
    """A physical step which increases the first colour. Return Y and w."""
    f, g = p[-1]
    if (f, g) == (1, 0):
        d = weights[-1]
        return (mul_power(x, d) if x is not None else None), d
    if g == 1:
        assert f
        if x is None:
            return None, None
        q = p[:-1] + ((f, 0),)

        def pulse(z):
            return root(q, weights[:-1] + (z,), seed, t)

        first = pulse(add(OMEGA, ONE))
        if first is None:
            return None, None
        y = jump(first, lambda z: pulse(add(z, ONE)))
        return y, y
    q = opened(p)
    if not feedback(p):
        w = step(q.table, weights[1:], q.marks, active, t)
        if w is None:
            return None, None
        assert w >= OMEGA and w == lead(w)
        return (mul_power(x, w) if x is not None else None), w
    if x is None or weights[-1] != ONE:
        return None, None

    a, r = earliest(q.table, len(q.table) - 1)
    a += 1
    if r == 2:
        v, u = unseal(p, weights, a)
        y = root(v, u, seed, t)
        return y, y
    if (f, g) != (a, 0):
        # The opened increment has a limit exponent. This is incompatible
        # with a polynomial last term in the new epsilon index.
        return None, None

    v, u = isolated(p, weights, a)
    # x already contains copy zero. Compute the first further copy.
    first = root(v, u, x, t)
    if first is None:
        return None, None
    y = jump(first, lambda z: root(v, u, z, t), strict=True)
    return y, y


def active(p, weights, t):
    x = root(p[:-1], weights[:-1], ONE, t)
    return action(p, weights, ONE, t, x)


def projection(p: Row, marks, b=0):
    if p and validate(p) != 2:
        raise ValueError("expected a two-row table")
    if not 0 <= b <= len(p):
        raise ValueError("bad boundary")
    m = frozenset(marks)
    if any(i < 1 or i > len(p) or p[i - 1][0] for i in m):
        raise ValueError("marks must select low zeros")
    y = series(p, (ONE,) * len(p), m, active, 1, b)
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
    print(">= epsilon_(omega^omega)" if y is None else fmt(y) if y else "0")
