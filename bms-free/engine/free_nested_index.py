"""Epsilon subscripts which can themselves contain variable-height towers.

All nonzero subscripts in one calculation use Nested. Zero is shared with
free_omega_towers.BASE, so omega-towers below epsilon_0 remain usable as
ordinary values and as subscripts. ZetaIndex and ETower are used for the next fixed-point interval.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache, total_ordering

import free_cnf as cnf
import free_omega_towers as ot


@lru_cache(8192)
def plain(x):
    """Return the old CNF representation once no tower variables remain."""
    if any(p.kind for p, _ in x):
        raise ValueError("subscript contains an atom or a free tower")
    return tuple((plain(p.base), b) for p, b in x)


@lru_cache(8192)
def native(x):
    return tuple((ot.Power(0, native(a)), b) for a, b in x)


def read(i):
    if isinstance(i, ZetaIndex):
        return ot.epsilon(i)
    if isinstance(i, ETower):
        return ot.epsilon(i.shifted(-1))
    if i == ot.BASE:
        return ot.ZERO
    return i.value if isinstance(i, Nested) else native(i.value)


def index(x):
    if x and x == ot.lead(x) and x[0][0].kind == 1:
        i = x[0][0].index
        if isinstance(i, ZetaIndex):
            return i
        if isinstance(i, ETower):
            return i.shifted(1)
    return Nested(x) if x else ot.BASE


@total_ordering
@dataclass(frozen=True, slots=True)
class Nested:
    """Nonzero index. Comparisons in the calculation involve this type and BASE."""

    value: ot.Ordinal

    def __lt__(self, other):
        if isinstance(other, Nested):
            return self.value < other.value
        if isinstance(other, ot.Index):
            return self.value < read(other)
        return NotImplemented

    def tail(self):
        return ot.exponent(self.value[-1][0])

    def move(self, step):
        if step == -1:
            assert ot.successor(self.value)
            return index(ot.drop_one(self.value))
        if step == 1:
            return index(ot.add(self.value, ot.ONE))
        raise ValueError("expected a unit change")

    def approach(self, t):
        return index(ot.approach(self.value, t))

    def bound(self, t):
        v, same = ot.limit(self.value, t)
        return None if same else index(v)

    def at(self, values):
        return index(ot.evaluate(self.value, values))

    def __str__(self):
        return "[" + ot.show(self.value) + "]"


@total_ordering
@dataclass(frozen=True, slots=True)
class ZetaIndex:
    """Subscript of the atom zeta_i = epsilon(zeta_i)."""

    i: int = 0

    def __lt__(self, other):
        if isinstance(other, (ZetaIndex, ETower)):
            return self.i < other.i
        if isinstance(other, (Nested, ot.Index)):
            return read(self) < read(other)
        return NotImplemented

    def tail(self):
        return read(self)

    def approach(self, t):
        return ETower(t, 0, bottom(self.i), self.i)

    def bound(self, t):
        return None

    def at(self, values):
        return self

    def __str__(self):
        return f"[Z{self.i}]"


@total_ordering
@dataclass(frozen=True, slots=True)
class ETower:
    """The epsilon atom with this index is E^(n_var+offset)(base).

    The base lies from bottom(i) up to but excluding E(bottom(i)).
    Later parameters inside it cannot change the order of tower heights.
    """

    var: int
    offset: int
    base: ot.Ordinal
    i: int = 0

    def shifted(self, n):
        return ETower(self.var, self.offset + n, self.base, self.i)

    def __lt__(self, other):
        if isinstance(other, ZetaIndex):
            return self.i <= other.i
        if isinstance(other, (Nested, ot.Index)):
            return read(self) < read(other)
        if not isinstance(other, ETower):
            return NotImplemented
        if self.i != other.i:
            return self.i < other.i
        if self.var != other.var:
            return self.var < other.var
        if self.offset != other.offset:
            return self.offset < other.offset
        return self.base < other.base

    def tail(self):
        return read(self)

    def approach(self, t):
        if self.base == bottom(self.i):
            return ETower(self.var, self.offset - 1, ot.approach(epsilon(self.base), t), self.i)
        assert not ot.successor(self.base)
        return ETower(self.var, self.offset, ot.approach(self.base, t), self.i)

    def bound(self, t):
        if self.var == t:
            return ZetaIndex(self.i)
        assert self.var < t
        y, same = ot.limit(self.base, t)
        if same:
            return None
        if y == epsilon(bottom(self.i)):
            return ETower(self.var, self.offset + 1, bottom(self.i), self.i)
        assert y < epsilon(bottom(self.i))
        return ETower(self.var, self.offset, y, self.i)

    def at(self, values):
        m = values[self.var] + self.offset
        assert m > 0
        y = ot.evaluate(self.base, values)
        for _ in range(m - 1):
            y = epsilon(y)
        return index(y)

    def __str__(self):
        return f"^({self.var}:{self.offset:+d})({ot.show(self.base)})"


def zeta(i=0):
    return ot.epsilon(ZetaIndex(i))


def bottom(i):
    return ot.add(zeta(i - 1), ot.ONE) if i else ot.ZERO


ZETA = zeta()


def zlevel(x):
    """Least finite i with x < zeta_i, also for sequences of parameters."""
    while x:
        p = x[0][0]
        if p.kind == 0:
            x = p.base
        elif isinstance(p.index, ZetaIndex):
            return p.index.i + 1
        elif isinstance(p.index, ETower):
            return p.index.i
        else:
            x = read(p.index)
    return 0


def epsilon(x=ot.ZERO):
    return ot.epsilon(index(x))


def strict(x):
    while x:
        p = x[0][0]
        if p.kind == 1:
            return ot.add(read(p.index), ot.ONE)
        if p.kind == 2:
            return read(p.index)
        x = p.base
    return ot.ZERO


def degree(x, y):
    """Leading exponent of the nonzero left difference x \\ y."""
    assert x < y
    for i, item in enumerate(y):
        if i >= len(x) or item != x[i]:
            return ot.exponent(item[0])
    raise AssertionError("missing increase")


def cover(x, unit):
    """Least multiple of unit whose epsilon number is at least x."""
    if x and x == ot.lead(x) and (p := x[0][0]).kind == 1:
        b = read(p.index)
        if not b or b[-1][0] >= unit[0][0]:
            return b
    return ot.add(strict(x), unit)


def old(x):
    """Convert a closed value for the ordinary standard-form encoder."""

    def adapt(p):
        if p.kind == 0:
            return ot.Power(0, old(p.base))
        if p.kind == 1:
            return ot.Power(1, index=ot.Index(value=plain(read(p.index))))
        raise ValueError("free parameter")

    return tuple((adapt(p), b) for p, b in x)


def left_difference(x, y):
    assert x <= y
    for i, (p, b) in enumerate(y):
        if i >= len(x) or p > x[i][0]:
            return y[i:]
        a = x[i][1]
        if a != b:
            c = cnf.add_coeff(b, (a[0], tuple(-j for j in a[1])))
            while c[0] and not c[1][0]:
                c = c[0] - 1, c[1][1:]
            return ((p, c),) + y[i + 1 :]
    return ot.ZERO
