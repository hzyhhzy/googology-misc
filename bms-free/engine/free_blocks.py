"""Exact two-row increments below epsilon_(omega squared).

None means that the increment reaches the cap. All represented weights
in the recursion are 1 or eventually greater than any fixed natural.
See free-blocks.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache
from free_bms import Row, parse, fmt, validate
from free_decide import passive, opened
from free_finite import FIRST, feedback, effective, mixed
from free_frontier import earliest
from free_omega_towers import (
    ZERO,
    ONE,
    OMEGA,
    epsilon,
    omega,
    add,
    log,
    lead,
    mul_power,
    rounded,
    approach,
    sup,
    encode,
    show,
    gap_bound,
    Index,
    BASE,
    strict_index,
)


@lru_cache(50000)
def series(p, weights, m, index, t=1, b=0):
    ans = ZERO
    if m:
        for j in range(b + 1, len(p) + 1):
            z = step(p[:j], weights[:j], frozenset(i for i in m if i <= j), index, t)
            if z is None:
                return None
            ans = add(ans, z)
    return ans


@lru_cache(128)
def border(band: int):
    return epsilon(Index(band))


@lru_cache(40000)
def high(p, weights, index, t):
    """Compute the least fixed point from the strict grade on each band."""
    f, g = p[-1]
    assert f and g == 1
    q = p[:-1] + ((f, 0),)

    def pulse(z):
        return step(q, weights[:-1] + (z,), FIRST, index, t)

    if index is None:
        y = pulse(add(OMEGA, ONE))
        if y is None:
            return None
        b = strict_index(y)
        z = pulse(add(epsilon(b), ONE))
        if z is None:
            return None
        a = strict_index(z)
        assert a >= b.move(1), (p, a, b)
        if a == b.move(1):
            return epsilon(b)
        if a.band == b.band:
            return border(b.band + 1)
        return None
    for j in range(index):
        first = add(border(j) if j else OMEGA, ONE)
        y = pulse(first)
        if y is None:
            return None
        b = strict_index(y)
        if b.band > j:
            continue
        assert b.band == j and (not j or b.shift or b.var), (p, show(y), b, j)
        if b == BASE:
            return epsilon()
        z = pulse(add(epsilon(b.move(-1)), ONE))
        if z is not None and z < epsilon(b):
            return epsilon(b)
        return border(j + 1) if j + 1 < index else None
    return None


def packet_cost(p, weights, d, index, t):
    addr = [0, 0]
    q = []
    u = []
    m = set()
    for i, (f, g) in enumerate(p[1:], 2):
        a = len(q) + 1
        addr.append(a)
        q.append((addr[f], addr[g]))
        u.append(weights[i - 1])
        if f == 1:
            m.add(a)
        if g == 1:
            q.append((a, 0))
            u.append(d)
    return step(tuple(q), tuple(u), frozenset(m), index, t)


@lru_cache(40000)
def repeated(p, weights, index, t):
    """Ordinary control with arbitrarily late active high returns."""
    # Only 1 and weights eventually larger than every fixed natural occur.
    if weights[-1] != ONE or index == 1:
        return None
    x = series(p[:-1], weights[:-1], FIRST, index, t)
    if x is None:
        return None
    if index is None:
        u = packet_cost(p, weights, add(OMEGA, ONE), index, t)
        if u is None:
            return None
        i = max(strict_index(x), strict_index(u))
        d = epsilon(i)
        z = packet_cost(p, weights, d, index, t)
        target = mul_power(d, ONE)
        assert z is None or z >= target, (p, i, show(u), show(z))
        return border(i.band + 1) if z == target else None
    for j in range(index - 1):
        if x >= border(j + 1):
            continue
        d0 = epsilon(Index(j, 0, 1))
        u = packet_cost(p, weights, d0, index, t)
        if u is None:
            return None
        if u >= border(j + 1):
            continue
        d = max(d0, epsilon(strict_index(u)))
        z = packet_cost(p, weights, d, index, t)
        target = mul_power(d, ONE)
        assert z is None or z >= target, (p, j, show(d), show(z))
        if z == target:
            return border(j + 1)
    return None


@lru_cache(40000)
def active(p, weights, index, t):
    # A higher cutoff may supply a different first-colour computation.
    if callable(index):
        return index(p, weights, t)
    if p[-1][1] == 1:
        y = high(p, weights, index, t)
        return y, y
    if feedback(p):
        y = repeated(p, weights, index, t)
        return y, y
    q = opened(p)
    w = step(q.table, weights[1:], q.marks, index, t)
    if w is None:
        return None, None
    assert w >= OMEGA and w == lead(w), (p, show(w))
    x = series(p[:-1], weights[:-1], FIRST, index, t)
    return (mul_power(x, w) if x is not None else None), w


@lru_cache(50000)
def step(p, weights, m, index, t):
    """Increment from the final physical position, not a truncated total."""
    if not m:
        return ZERO
    n = len(p)
    f, g = p[-1]
    if not (f or g):
        return weights[-1] if n in m else ZERO
    a, r = earliest(p, n - 1)
    start = a + int(r > 1)
    if start > max(m):
        return ZERO
    if a > 1:
        q = ((0, 0),) + tuple((i - a + 1 if i else 0, j - a + 1 if j else 0) for i, j in p[a:])
        s = frozenset(i - a + 1 for i in m if i >= start)
        return step(q, weights[a - 1 :], s, index, t)
    if r > 1:
        u = passive(p, m - FIRST)
        w = tuple(weights[i - 1] if i else ONE for i in u.origin[1:])
        return series(u.table, w, u.marks, index, t, u.boundary)
    assert weights[0] == ONE
    if (f, g) == (1, 0):
        v = series(p[:-1], weights[:-1], m, index, t)
        return mul_power(v, weights[-1]) if v is not None else None

    y, w = active(p, weights, index, t)
    if w is None or (1 in m and y is None):
        return None
    if m == FIRST:
        return y
    m0 = m - FIRST
    old = series(p[:-1], weights[:-1], m0 - {n}, index, t)
    if old is None:
        return None
    if y is None and effective(p, m0):
        return None
    h = w
    if not any(j == 1 for _, j in p):
        q = opened(p)
        k = step(q.table, weights[1:], frozenset(i - 1 for i in m0), index, t)
        if k is None:
            return None
        mu = log(k) if k else ZERO
    else:
        v = ONE if y is None else add(approach(log(y), t), ONE)
        q, u, ms = mixed(p, weights, m0, v)
        a, b, c = (step(q, u, s, index, t + 1) for s in ms)
        if a is None or c is None or (y is not None and b is None):
            return None
        z = sup(a, t)
        gap = sup(log(b), t) if b and y is not None else ZERO
        mu = sup(log(c), t) if c else ZERO
        v0 = gap if y is not None and gap >= y else ZERO
        h = max(w, z, v0)
        # With variable exponents a supremum can first reach the cutoff.
        cap = getattr(index, "cutoff", None)
        if cap is not None and max(h, mu) >= cap:
            return None
        assert h == lead(h) and (v0 <= log(h) or gap_bound(v0, w, t) <= h), (
            fmt(p),
            m,
            show(w),
            show(y) if y else None,
            show(v0),
            show(z),
            show(mu),
        )
    u = add(log(old) if old else ZERO, h)
    z = omega(max(u, rounded(mu, h)))
    return max(z, y) if 1 in m else z


def projection(p: Row, marks, b: int = 0, *, bands: int | None = None):
    if p and validate(p) != 2:
        raise ValueError("expected a two-row table")
    if bands is not None and bands < 1 or not 0 <= b <= len(p):
        raise ValueError("invalid cap or boundary")
    m = frozenset(marks)
    if any(i < 1 or i > len(p) or p[i - 1][0] for i in m):
        raise ValueError("marks must select low zeros")
    x = series(p, (ONE,) * len(p), m, bands, 1, b)
    if x is None:
        return None
    assert bands is None or x < border(bands), (p, bands, show(x))
    return encode(x)


def normalize(p: Row, *, bands: int | None = None):
    return projection(p, {i for i, c in enumerate(p, 1) if not c[0]}, bands=bands)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--marks", nargs="+", type=int)
    cli.add_argument("--boundary", type=int, default=0)
    cli.add_argument("--bands", type=int)
    a = cli.parse_args()
    try:
        p = parse(" ".join(a.columns))
        m = a.marks if a.marks is not None else {i for i, c in enumerate(p, 1) if not c[0]}
        q = projection(p, m, a.boundary, bands=a.bands)
        cap = "epsilon_(omega * " + str(a.bands) + ")" if a.bands else "epsilon_(omega^2)"
        print(">= " + cap if q is None else fmt(q) if q else "0")
    except ValueError as e:
        cli.error(str(e))
