"""Two-row first-colour shifts below epsilon_(epsilon_0). See free-charges.zh-CN.md."""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, fmt, parse, validate
from free_frontier import earliest
from free_decide import _single, opened
from free_finite import FIRST, feedback, mixed
from free_blocks import packet_cost, series, step
from free_polynomial import isolated, unseal
from free_nested_index import epsilon, strict, degree, cover, old, left_difference
from free_omega_towers import (
    ONE,
    ZERO,
    OMEGA,
    add,
    omega,
    log,
    lead,
    mul_power,
    approach,
    sup,
    rounded,
    show,
    encode,
    Ordinal,
    drop_one,
)

SMALL = epsilon()
LIMIT = epsilon(SMALL)
TEST = add(SMALL, ONE)


class Cost(NamedTuple):
    value: Ordinal
    shift: Ordinal
    last: Ordinal

    @property
    def order(self):
        return log(self.shift) if self.shift else ZERO


def cost(y, shift=ZERO, last=ZERO):
    if y is None:
        return None
    assert y < LIMIT and shift < SMALL and last < SMALL, (show(y), show(shift), show(last))
    return Cost(y, shift, last)


def spent(x, index, jump):
    return cost(epsilon(index), add(x.shift, add(jump, ONE)), jump)


def active(p, weights, t):
    y = root(p, weights, t)
    if p[-1][1] == 1 or feedback(p):
        z = y.value if y else None
        return z, z
    if y:
        return y.value, regular(p, weights, t)
    return None, regular(p, weights, t)


active.cutoff = LIMIT


@lru_cache(50000)
def regular(p, weights, t):
    q = opened(p)
    return step(q.table, weights[1:], q.marks, active, t)


def high(p, weights, t, x):
    f = p[-1][0]
    assert f
    b = strict(x.value)
    if f == 1:
        return cost(epsilon(b), add(x.shift, ONE), ONE)

    q = p[:-1] + ((f, 0),)
    if feedback(q):
        return None

    def test(z):
        return regular(q, weights[:-1] + (z,), t)

    if not b and (u := test(ONE)) is not None and u < SMALL:
        return cost(SMALL, add(x.shift, ONE), ONE)
    u = test(TEST)
    if u is None:
        return None
    b = max(b, strict(u))
    v = test(add(epsilon(b), ONE))
    if v is None:
        return None
    r = add(b, ONE)
    j = strict(v)
    assert j >= r, (p, show(v), show(r))
    if j == r:
        return cost(epsilon(b), add(x.shift, ONE), ONE)
    jump = omega(add(degree(r, j), ONE))
    return spent(x, add(b, jump), jump)


def iteration(p, weights, t, a, x, v, variant=None):
    if variant is not None:
        p = p[: a - 1] + ((variant, p[a - 1][1]),) + p[a:]
    q, w = isolated(p, weights, a)
    y = root(q, w, t)
    if y is None:
        return None
    assert y.shift, (p, a, variant)
    jump = omega(add(y.order, v))
    return spent(x, add(max(strict(x.value), strict(y.value)), jump), jump)


def opened_at(p, weights, a):
    """Open 1 at size omega^TEST and retain original addresses from a onwards."""
    addr = [0] * a
    q, w = [], []
    for i in range(a, len(p) + 1):
        f, g = p[i - 1]
        j = len(q) + 1
        addr.append(j)
        q.append((addr[f], addr[g]))
        w.append(weights[i - 1])
        if g == 1:
            q.append((j, 0))
            w.append(TEST)
    return tuple(q), tuple(w)


def independent(p, weights, a, b, v=None):
    """Open a while retaining actual returns to the outer root 1."""
    addr = [0] * b
    addr[1] = 1
    q, w = [(0, 0)], [ONE]
    for i in range(b, len(p) + 1):
        f, g = p[i - 1]
        j = len(q) + 1
        addr.append(j)
        q.append((addr[f], addr[g]))
        w.append(weights[i - 1])
        if g == a and v is not None:
            q.append((j, 0))
            w.append(v)
    return tuple(q), tuple(w)


def calls(p, weights, t, a, b, track):
    q, u = opened_at(p, weights, a)
    if feedback(q):
        return None
    w = regular(q, u, t)
    if w is None or w >= SMALL:
        return None
    assert w >= OMEGA
    if not track:
        return w, w, ZERO, False
    y = root(q, u, t)
    small = y is not None and y.value < SMALL
    if small:
        v = add(approach(log(y.value), t), ONE)
    else:
        v = TEST
    h = w
    if any(g == 1 for _, g in q):
        j, r, (ends, gaps, _) = mixed(q, u, frozenset(), v)
        z = step(j, r, ends, active, t + 1)
        if z is None or (z := sup(z, t)) >= SMALL:
            return None
        h = max(w, z)
        gap = step(j, r, gaps, active, t + 1)
        if gap is None:
            return None
        m = sup(log(gap), t) if gap else ZERO
        if small:
            if m >= SMALL:
                return None
            if m >= y.value:
                h = max(h, m)
        elif m >= omega(TEST):
            return None
    assert h == lead(h)
    original = ((0, 0),) + tuple((max(f - a + 1, 0), max(g - a + 1, 0)) for f, g in p[a:])
    d = opened(original)
    m = frozenset(i - a for i in range(a + 1, len(p) + 1) if p[i - 1][0] == 1)
    one = not small and bool(_single(d.table, m) & d.packets)
    # When the open-root count is large, no internal low address
    # in a high call to a can be exposed on this interval.
    j, r = independent(p, weights, a, b, v if small else None)
    z = root(j, r, t + 1)
    if z is None:
        return None
    mu = sup(log(z.last), t) if z.last else ZERO
    if mu >= SMALL:
        return None
    return w, h, mu, one


def composed(p, weights, t, a, x):
    if p[-1][1] == a:
        return None
    q = opened(p)
    other = frozenset(i for i in q.marks if i >= a)
    track = bool(q.packets & _single(q.table, other))
    r = tuple((max(i - a, 0), max(j - a, 0)) for i, j in p[a:])
    k, row = earliest(r, len(r) - 1)
    b = k + a
    if row == 2:
        return boxed(p, weights, t, b, x)
    costs = calls(p, weights, t, a, b, track)
    if costs is None:
        return None
    w, h, mu, one = costs
    u = packet_cost(p, weights, TEST, active, t)
    if u is None:
        return None
    v, r = isolated(p, weights, a)

    def base(c):
        return root((v[0], (c, v[1][1])) + v[2:], r, t)

    b = base(p[a - 1][0])
    assert b is not None
    power = add(b.order, w)
    if track:
        b0 = base(int(one))
        if b0 is None:
            return None
        power = max(power, add(b0.order, h), rounded(mu, h))
    jump = omega(power)
    bound = max(add(strict(x.value), jump), cover(u, jump))
    return spent(x, bound, jump)


def boxed(p, weights, t, a, x):
    q, u = unseal(p, weights, a)
    v = root(q, u, t)
    if v is None:
        return None
    d = left_difference(x.shift, v.shift)
    assert d and d == add(lead(d), ONE), (p, q, show(d))
    return cost(v.value, v.shift, lead(d))


@lru_cache(50000)
def root(p, weights, t=1):
    assert p and p[0] == (0, 0) and weights[0] == ONE
    if len(p) == 1:
        return cost(ONE)
    x = root(p[:-1], weights[:-1], t)
    if x is None:
        return None
    if earliest(p, len(p) - 1) != (1, 1):
        return cost(x.value, x.shift)
    f, g = p[-1]
    if (f, g) == (1, 0):
        return cost(mul_power(x.value, weights[-1]), x.shift)
    if g == 1:
        return high(p, weights, t, x)
    if not feedback(p):
        w = regular(p, weights, t)
        return None if w is None else cost(mul_power(x.value, w), x.shift)
    if weights[-1] >= SMALL:
        return None
    a, r = earliest(opened(p).table, len(p) - 2)
    a += 1
    if r == 2 and g == a and f <= 1:
        return iteration(p, weights, t, a, x, ONE, f)
    if r == 2:
        return boxed(p, weights, t, a, x)
    if (f, g) == (a, 0):
        return iteration(p, weights, t, a, x, weights[-1])
    return composed(p, weights, t, a, x)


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
    return None if y is None else encode(old(y))


def normalize(p: Row):
    return projection(p, (i for i, c in enumerate(p, 1) if not c[0]))


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    v = normalize(p)
    print(">= epsilon_(epsilon_0)" if v is None else fmt(v))
