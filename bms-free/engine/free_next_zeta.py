"""Two-row symbolic projections below zeta_omega. See free-next-zeta.zh-CN.md."""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, fmt, parse, validate
from free_frontier import earliest
from free_decide import _single, _flags, opened
from free_finite import FIRST, feedback, mixed, effective
from free_blocks import series, step
from free_polynomial import isolated, unseal
from free_nested_index import (
    ZetaIndex,
    zeta,
    zlevel,
    ETower,
    epsilon,
    strict,
    degree,
    cover,
    read,
    left_difference,
)
from free_omega_towers import (
    ONE,
    ZERO,
    add,
    omega,
    log,
    lead,
    mul_power,
    approach,
    sup,
    rounded,
    show,
    Ordinal,
)

from free_epsilon import iterate
from arithmetic import plus, exp_omega

FIXED = parse("00 11 21")
LIMIT = parse("00 11 21 20")


@lru_cache(32768)
def encode(x):
    """Closed values below zeta_omega."""
    out = ()
    for p, (k, b) in x:
        if k or p.kind == 2 or isinstance(p.index, ETower):
            raise ValueError("free parameter")
        if p.kind == 1:
            i = read(p.index)
            if isinstance(p.index, ZetaIndex):
                a = FIXED + tuple(
                    c for j in range(1, p.index.i + 1) for c in ((1, 1), (2 * j + 2, 1))
                )
            else:
                a = iterate(((0, 0),), encode(add(ONE, i)))
        else:
            a = exp_omega(encode(p.base), 2)
        for _ in range(b[0]):
            out = plus(out, a)
    return out


class Cost(NamedTuple):
    """A missing shift or last field marks a zeta closure in that interval."""

    value: Ordinal
    shift: Ordinal | None
    last: Ordinal | None

    @property
    def order(self):
        assert self.shift is not None
        return log(self.shift) if self.shift else ZERO


def cost(y, shift=ZERO, last=ZERO):
    if y is None:
        return None
    return Cost(y, shift, last)


def shift(x, y):
    return None if x.shift is None else add(x.shift, y)


def spent(x, index, jump):
    return cost(epsilon(index), shift(x, add(jump, ONE)), jump)


def active(p, weights, t):
    y = root(p, weights, t)
    if p[-1][1] == 1 or feedback(p):
        z = y.value if y else None
        return z, z
    return (y.value if y else None), regular(p, weights, t)


@lru_cache(50000)
def regular(p, weights, t):
    q = opened(p)
    return step(q.table, weights[1:], q.marks, active, t)


def high(p, weights, t, x):
    """Separate an epsilon closure from a zeta closure by two trial weights."""
    f = p[-1][0]
    assert f
    b = strict(x.value)
    if f == 1:
        return cost(epsilon(b), shift(x, ONE), ONE)
    q = p[:-1] + ((f, 0),)
    again = feedback(q)

    def test(z):
        w = weights[:-1] + (z,)
        if not again:
            return regular(q, w, t)
        y = root(q, w, t)
        return None if y is None else y.value

    u = test(ONE)
    if u is None:
        return None
    b = max(b, strict(u))
    if not again:
        v = test(add(epsilon(b), ONE))
        if v is None:
            return None
        r = add(b, ONE)
        j = strict(v)
        if j < epsilon(b):
            assert j >= r
            if j == r:
                return cost(epsilon(b), shift(x, ONE), ONE)
            jump = omega(add(degree(r, j), ONE))
            return spent(x, add(b, jump), jump)
    i = max(zlevel(x.value), zlevel(u))
    v = test(add(zeta(i), ONE))
    if v is None or zlevel(v) > i + 1:
        return None
    assert zlevel(v) == i + 1
    return cost(zeta(i), None, None)


def iteration(p, weights, t, a, x, v, variant=None):
    if variant is not None:
        p = p[: a - 1] + ((variant, p[a - 1][1]),) + p[a:]
    q, w = isolated(p, weights, a)
    y = root(q, w, t)
    if y is None or y.shift is None:
        return None
    assert y.shift, (p, a, variant)
    jump = omega(add(y.order, v))
    return spent(x, add(max(strict(x.value), strict(y.value)), jump), jump)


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


class Calls(NamedTuple):
    growth: Ordinal
    mixed_growth: Ordinal
    extra_order: Ordinal
    low_one: bool


def calls(p, weights, t, a, b, track, q, hot, y):
    """Return the exponents in (7). y is absent on the large branch."""
    u = weights[a - 1 :]
    d = opened(q)
    if y is None:
        # No high return to a can be active here. On the residual low
        # count, even a single use of a first-root head would be too large.
        if q[-1][1] == 1 or feedback(q):
            return None
        if _single(d.table, d.marks) & {i - 1 for i in hot if i > 1}:
            return None
        w = regular(q, u, t)
        if w is None:
            return None
        if not track:
            return Calls(w, w, ZERO, False)
        if effective(q, frozenset()):
            return None
        # Without a return to an internal address the independent
        # computation is a direct subtable. Keep the whole interval,
        # even when its earliest inner cut overwrites the low slot.
        b = a + 1
        v = ONE
    else:
        assert track, (p, a, b)
        w = active(q, u, t)[1]
        assert w is not None
        v = add(approach(log(y.value), t), ONE)
    h = w
    if any(g == 1 for _, g in q):
        j, r, (ends, gaps, _) = mixed(q, u, frozenset(), v)
        if hot:
            ix = 1
            glowing = set()
            for i, (f, g) in enumerate(q[1:], 2):
                if i in hot:
                    glowing.add(ix)
                ix += 4 if g == 1 else 1
            if glowing & _single(j, ends | gaps):
                return None
        z = step(j, r, ends, active, t + 1)
        if z is None:
            return None
        h = max(w, sup(z, t))
        if y:
            g = step(j, r, gaps, active, t + 1)
            if g is None:
                return None
            m = sup(log(g), t) if g else ZERO
            if m >= y.value:
                h = max(h, m)
    assert h == lead(h)
    m = frozenset(i - a for i in range(a + 1, len(p) + 1) if p[i - 1][0] == 1)
    one = y is None and bool(_single(d.table, m) & d.packets)
    if p[-1] == (a, a):
        assert y and h == w
        return Calls(w, h, ZERO, False)
    j, r = independent(p, weights, a, b, v if y else None)
    z = root(j, r, t + 1)
    if z is None or z.last is None:
        return None
    mu = sup(log(z.last), t) if z.last else ZERO
    return Calls(w, h, mu, one)


def composed(p, weights, t, a, x):
    q = opened(p)
    other = frozenset(i for i in q.marks if i >= a)
    track = bool(q.packets & _single(q.table, other))
    r = tuple((max(i - a, 0), max(j - a, 0)) for i, j in p[a:])
    k, row = earliest(r, len(r) - 1)
    b = k + a
    suffix = ((0, 0),) + tuple((max(f - a + 1, 0), max(g - a + 1, 0)) for f, g in p[a:])
    hot = frozenset(i - a + 1 for i in range(a, len(p) + 1) if p[i - 1][1] == 1)
    through = bool(hot & _flags(suffix, FIRST))
    y = None if through else root(suffix, weights[a - 1 :], t)
    if row == 2 and y is not None:
        return boxed(p, weights, t, b, x)
    costs = calls(p, weights, t, a, b, track, suffix, hot, y)
    if costs is None:
        return None
    w, h, mu, one = costs
    u = regular(p, weights, t)
    if u is None:
        return None
    v, r = isolated(p, weights, a)

    def base(c):
        return root((v[0], (c, v[1][1])) + v[2:], r, t)

    b = base(p[a - 1][0])
    assert b is not None
    if b.shift is None:
        return None
    power = add(b.order, w)
    if track:
        b0 = base(int(one))
        if b0 is None or b0.shift is None:
            return None
        power = max(power, add(b0.order, h), rounded(mu, h))
    jump = omega(power)
    bound = max(add(strict(x.value), jump), cover(u, jump))
    return spent(x, bound, jump)


def boxed(p, weights, t, a, x):
    q, u = unseal(p, weights, a)
    v = root(q, u, t)
    if v is None or v.shift is None:
        return None
    assert x.shift is not None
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
    a, r = earliest(opened(p).table, len(p) - 2)
    a += 1
    if a > 2 or (r == 2 and p[a - 1][0]):
        # Only 1 is externally visible to the active suffix. On a high
        # entrance to a its original low slot is never used in the step.
        def move(i):
            return i - a + 2 if i >= a else int(i == 1)

        q = ((0, 0),) + tuple((move(i), move(j)) for i, j in p[a - 1 :])
        if r == 2:
            q = q[:1] + ((0, q[1][1]),) + q[2:]
        z = root(q, (ONE,) + weights[a - 1 :], t)
        if z is None:
            return None
        assert z.last and z.value[0][0].kind == 1
        i = max(read(z.value[0][0].index), add(strict(x.value), z.last))
        return spent(x, i, z.last)
    if x.shift is None:
        return None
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
    return None if y is None else encode(y)


def normalize(p: Row):
    return projection(p, (i for i, c in enumerate(p, 1) if not c[0]))


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    v = normalize(p)
    print(">= zeta_omega" if v is None else fmt(v))
