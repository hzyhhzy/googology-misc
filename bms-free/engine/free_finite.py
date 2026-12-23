"""Exact two-row increments below a chosen finite-index epsilon number.

All inputs use backwards parents. The cap is an ordinal, never a bound
on the number of copies or search depth. The special value None denotes
'an increment at least epsilon[index]'. See free-finite.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache
from free_bms import Row, parse, fmt, validate
from free_decide import passive, opened, _single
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
)

FIRST = frozenset({1})


@lru_cache(32768)
def feedback(p):
    """Some live high cut to address one can occur after the prefix."""
    q = opened(p)
    return bool(_single(q.table, q.marks) & q.packets)


@lru_cache(32768)
def effective(p, m):
    u = opened(p, m, gap=True)
    from free_decide import _flags

    return bool(_flags(u.table, u.marks, u.boundary) & u.packets)


def mixed(p, weights, m, v, one=ONE):
    """Open high returns as e G L_e^v D. Omit the last D on a final return."""
    addr = [0, 0]
    q = []
    w = []
    original = set()
    gaps = set()
    ends = set()
    for i, (f, g) in enumerate(p[1:], 2):
        a = len(q) + 1
        addr.append(a)
        if i in m:
            original.add(a)
        q.append((addr[f], addr[g]))
        w.append(weights[i - 1])
        if g == 1:
            assert w[-1] == one
            gaps.add(a + 1)
            q.extend(((0, 0), (a, 0)))
            w.extend((one, v))
            if i < len(p):
                ends.add(a + 3)
                q.append((0, 0))
                w.append(one)
    return tuple(q), tuple(w), tuple(map(frozenset, (ends, gaps, original)))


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


@lru_cache(50000)
def high(p, weights, index, t):
    """The closing high return. Test continuity below successive fixed points."""
    f, g = p[-1]
    assert g == 1 and f
    q = p[:-1] + ((f, 0),)
    for i in range(index):
        e = epsilon(i)
        pulse = add(approach(e, t), ONE)
        y = step(q, weights[:-1] + (pulse,), FIRST, index, t + 1)
        if y is not None and y < e:
            return e
    return None


@lru_cache(50000)
def active(p, weights, index, t):
    """Return X(P) and w with X(P^-)*omega^w=X(P), capped independently."""
    if p[-1][1] == 1:
        y = high(p, weights, index, t)
        return y, y
    if feedback(p):
        # Arbitrarily late active high returns give arbitrarily many
        # consecutive strict epsilon increases.
        return None, None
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


def projection(p: Row, marks, b: int = 0, *, index: int = 1):
    if p and validate(p) != 2:
        raise ValueError("expected a two-row table")
    if index < 0 or not 0 <= b <= len(p):
        raise ValueError("invalid cap or boundary")
    m = frozenset(marks)
    if any(i < 1 or i > len(p) or p[i - 1][0] for i in m):
        raise ValueError("marks must select low zeros")
    x = series(p, (ONE,) * len(p), m, index, 1, b)
    if x is None:
        return None
    assert x < epsilon(index), (p, index, show(x))
    return encode(x)


def normalize(p: Row, *, index: int = 1):
    return projection(p, {i for i, c in enumerate(p, 1) if not c[0]}, index=index)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--marks", nargs="+", type=int)
    cli.add_argument("--boundary", type=int, default=0)
    cli.add_argument("--index", type=int, default=1)
    a = cli.parse_args()
    try:
        p = parse(" ".join(a.columns))
        m = a.marks if a.marks is not None else {i for i, c in enumerate(p, 1) if not c[0]}
        q = projection(p, m, a.boundary, index=a.index)
        print(">= epsilon_" + str(a.index) if q is None else fmt(q) if q else "0")
    except ValueError as e:
        cli.error(str(e))
