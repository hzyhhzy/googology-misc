"""Symbolic Cantor arithmetic with fixed points indexed below epsilon-zero.

A variable height tower is omega iterated n_i + offset times at a bottom
in the open interval between two successive fixed points. Later natural
parameters tend to infinity first. Only approach() creates new towers.
"""

from __future__ import annotations
from dataclasses import dataclass, field
from functools import lru_cache, total_ordering
from arithmetic import plus, exp_omega, log_head, units
from parents import Row
from free_cnf import UNIT, Coefficient, variable, add_coeff


import free_cnf as cnf


def natural(n):
    return ((cnf.ZERO, (0, (n,))),) if n else cnf.ZERO


def instantiate(y, values):
    z = cnf.ZERO
    for a, (v, c) in y:
        m = c[-1] + sum(t * values[v - j] for j, t in enumerate(c[:-1]) if t)
        assert m >= 0
        if m:
            z = cnf.add(z, ((instantiate(a, values), (0, (m,))),))
    return z


@dataclass(frozen=True, slots=True, init=False, order=True)
class Index:
    """An epsilon subscript in symbolic Cantor normal form.

    Index(band, var, shift) retains its previous meaning below omega
    squared. Use Index(value=...) for arbitrary subscripts below epsilon_0.
    """

    value: cnf.Ordinal

    def __init__(self, band=0, var=0, shift=0, *, coeffs=None, value=None):
        if value is None:
            if coeffs is None:
                coeffs = ((var, shift), (0, band))
            out = []
            for k, (v, s) in reversed(tuple(enumerate(coeffs))):
                if v < 0 or (not v and s < 0):
                    raise ValueError("negative epsilon index")
                if v or s:
                    c = add_coeff(variable(v), (0, (s,))) if v else (0, (s,))
                    out.append((natural(k), c))
            value = tuple(out)
        object.__setattr__(self, "value", value)

    def coeff(self, level):
        for a, (v, c) in self.value:
            if a == natural(level):
                return v, c[-1]
        return 0, 0

    @property
    def band(self):
        if self.value >= cnf.omega(natural(2)) or self.coeff(1)[0]:
            raise ValueError("outside fixed omega bands")
        return self.coeff(1)[1]

    @property
    def var(self):
        return self.coeff(0)[0]

    @property
    def shift(self):
        return self.coeff(0)[1]

    def move(self, i: int, level=0):
        """Increment the chosen coefficient, dropping lower powers."""
        if i > 0:
            return Index(value=cnf.add(self.value, ((natural(level), (0, (i,))),)))
        if not i:
            return self
        assert i == -1 and self.value and self.value[-1][0] == natural(level)
        return Index(value=cnf.drop_one(self.value))

    def tail(self):
        return self.value[-1][0] if self.value else cnf.ZERO

    def approach(self, t):
        assert self.tail()
        return Index(value=cnf.approach(self.value, t))

    def bound(self, t):
        y, same = cnf.limit(self.value, t)
        if not same:
            return Index(value=y)

    def increase_degree(self, bigger):
        assert self < bigger
        for k, term in enumerate(bigger.value):
            if k >= len(self.value) or self.value[k] != term:
                return term[0]
        raise AssertionError("missing increase")

    def increase(self, bigger):
        d = self.increase_degree(bigger)
        if not d:
            return 0
        assert len(d) == 1 and not d[0][0] and not d[0][1][0]
        return d[0][1][1][0]

    def at(self, values):
        return Index(value=instantiate(self.value, values))

    def __str__(self):
        return cnf.show(self.value)


BASE = Index()


@total_ordering
@dataclass(frozen=True, slots=True)
class Power:
    # type 0: omega^base. type 1: epsilon[index].
    # type 2: tower tending to epsilon[index] at parameter var.
    kind: int = 0
    base: tuple = ()
    index: Index = BASE
    var: int = 0
    offset: int = 0
    _hash: int | None = field(init=False, default=None, compare=False, repr=False)

    def __hash__(self):
        # Cache immutable subtrees shared by many calls to step and series.
        # Keep the same value as the generated hash on the five data fields.
        v = self._hash
        if v is None:
            v = hash((self.kind, self.base, self.index, self.var, self.offset))
            object.__setattr__(self, "_hash", v)
        return v

    def __lt__(self, other):
        if self.kind == 0 or other.kind == 0:
            return exponent(self) < exponent(other)
        if self.index != other.index:
            return self.index < other.index
        if self.kind != other.kind:
            return self.kind > other.kind
        if self.kind == 1:
            return False
        if self.var != other.var:
            return self.var < other.var
        a, b = self.base, other.base
        for _ in range(self.offset - other.offset):
            a = omega(a)
        for _ in range(other.offset - self.offset):
            b = omega(b)
        return a < b


Ordinal = tuple[tuple[Power, Coefficient], ...]
ZERO: Ordinal = ()
ONE: Ordinal = ((Power(), UNIT),)
OMEGA: Ordinal = ((Power(0, ONE), UNIT),)


def unit(p: Power) -> Ordinal:
    return ((p, UNIT),)


@lru_cache(None)
def epsilon(i: int | Index = 0) -> Ordinal:
    if isinstance(i, int):
        i = Index(shift=i)
    return unit(Power(1, index=i))


def strict_index(x: Ordinal) -> Index:
    """Least i such that x < epsilon_i."""
    while x:
        p = x[0][0]
        if p.kind == 1:
            return p.index.move(1)
        if p.kind == 2:
            return p.index
        x = p.base
    return BASE


def tower(index: Index, t: int, h: int, base: Ordinal) -> Ordinal:
    # Strip finite outer powers so equality also uses tuple equality.
    while len(base) == 1 and base[0][1] == UNIT and base != ONE:
        a = base[0][0]
        if a.kind == 1:
            return base
        assert not a.kind
        base = a.base
        h += 1
    assert base
    return unit(Power(2, base, index, t, h))


def omega(x: Ordinal) -> Ordinal:
    if not x:
        return ONE
    if len(x) == 1 and x[0][1] == UNIT:
        a = x[0][0]
        if a.kind == 1:
            return x
        if a.kind == 2:
            return tower(a.index, a.var, a.offset + 1, a.base)
    return unit(Power(0, x))


def exponent(p: Power) -> Ordinal:
    if p.kind == 1:
        return unit(p)
    if p.kind == 2:
        return tower(p.index, p.var, p.offset - 1, p.base)
    return p.base


def log(x: Ordinal) -> Ordinal:
    if not x:
        raise ValueError("zero has no logarithm")
    return exponent(x[0][0])


def lead(x: Ordinal) -> Ordinal:
    return unit(x[0][0]) if x else ZERO


def add(x: Ordinal, y: Ordinal) -> Ordinal:
    if not x or not y:
        return x or y
    a, b = y[0]
    n = len(x)
    while n and x[n - 1][0] < a:
        n -= 1
    if n and x[n - 1][0] == a:
        return x[: n - 1] + ((a, add_coeff(x[n - 1][1], b)),) + y[1:]
    return x[:n] + y


def mul_power(x: Ordinal, y: Ordinal) -> Ordinal:
    return omega(add(log(x), y)) if x and y else x


def rounded(x: Ordinal, h: Ordinal) -> Ordinal:
    assert h and h == lead(h)
    for i, (a, _) in enumerate(x):
        if a < h[0][0]:
            return add(x[:i], h)
    return x


def successor(x: Ordinal) -> bool:
    return bool(x) and x[-1][0] == ONE[0][0]


def drop_one(x: Ordinal) -> Ordinal:
    a, b = x[-1]
    if b == UNIT:
        return x[:-1]
    assert b > UNIT
    return x[:-1] + ((a, add_coeff(b, (0, (-1,)))),)


def power_approach(a: Ordinal, t: int) -> Ordinal:
    if successor(a):
        return ((omega(drop_one(a))[0][0], variable(t)),)
    return omega(approach(a, t))


@lru_cache(32768)
def approach(x: Ordinal, t: int) -> Ordinal:
    if not x:
        raise ValueError("empty interval")
    rest = drop_one(x)
    p = x[-1][0]
    if p.kind == 1:
        i = p.index
        if i.tail():
            v = epsilon(i.approach(t))
        else:
            bottom = add(epsilon(i.move(-1)), ONE) if i != BASE else ONE
            v = tower(i, t, 0, bottom)
    elif p.kind == 2:
        v = tower(p.index, p.var, p.offset - 1, power_approach(p.base, t))
    elif not p.base:
        return rest
    else:
        v = power_approach(p.base, t)
    return add(rest, v)


@lru_cache(32768)
def limit(x: Ordinal, t: int) -> tuple[Ordinal, bool]:
    for i, (p, b) in enumerate(x):
        if (bound := p.index.bound(t)) is not None:
            return add(x[:i], epsilon(bound)), False
        if p.kind == 2 and p.var == t:
            return add(x[:i], epsilon(p.index)), False
        assert p.var < t and b[0] <= t
        if p.base:
            y, same = limit(p.base, t)
            if not same:
                a = tower(p.index, p.var, p.offset, y) if p.kind == 2 else omega(y)
                return add(x[:i], a), False
        if b[0] == t:
            return add(x[:i], omega(add(exponent(p), ONE))), False
    return x, True


def sup(x: Ordinal, t: int) -> Ordinal:
    return limit(x, t)[0]


def gap_bound(v: Ordinal, w: Ordinal, t: int) -> Ordinal:
    if not v:
        return w
    assert v > ONE and w >= OMEGA and lead(w) == w
    x = log(v)
    if v != lead(v):
        return omega(add(x, log(w)))
    return sup(omega(add(approach(x, t), log(w))), t)


def evaluate(x: Ordinal, values: dict[int, int]) -> Ordinal:
    """Instantiate parameters. Intended for tests with increasing values."""
    s = ZERO
    for p, (k, b) in x:
        times = b[-1] + sum(c * values[k - i] for i, c in enumerate(b[:-1]) if c)
        assert times >= 0
        if p.kind == 1:
            y = epsilon(p.index.at(values))
        elif p.kind == 2:
            y = evaluate(p.base, values)
            assert values[p.var] + p.offset >= 0
            for _ in range(values[p.var] + p.offset):
                y = omega(y)
        else:
            y = omega(evaluate(p.base, values))
        if times:
            s = add(s, ((y[0][0], (0, (times,))),))
    return s


@lru_cache(16384)
def encode(x: Ordinal, h=2) -> Row:
    s = ()
    for p, (k, b) in x:
        if k or p.kind == 2:
            raise ValueError("free parameter")
        if p.kind == 1:
            if h < 2:
                raise ValueError("epsilon requires two rows")
            high = (1, 1) + (0,) * (h - 2)
            runs = cnf.encode(cnf.add(cnf.ONE, p.index.value), h)
            a = ((0,) * h,) + tuple(
                high if not c[0] else (c[0] + 1,) + (0,) * (h - 1) for c in runs
            )
        else:
            a = exp_omega(encode(p.base, h), h)
        for _ in range(b[0]):
            s = plus(s, a)
    return s


@lru_cache(16384)
def decode(p: Row) -> Ordinal:
    a = ZERO
    for u in units(p):
        b = log_head(u)
        if u == b:
            if len(u) < 2 or len(u[0]) < 2:
                raise ValueError("missing epsilon constructor")
            b = tuple((max(0, c[0] - 1),) for c in u[1:])
            i = cnf.decode(b)
            if i < cnf.OMEGA:
                i = cnf.predecessor(i)
            y = epsilon(Index(value=i))
            if u != encode(y, len(u[0])):
                raise ValueError("outside epsilon subscripts below epsilon-zero")
        else:
            y = omega(decode(b))
        a = add(a, y)
    return a


def show(x: Ordinal) -> str:
    def coefficient(k):
        d, b = k
        if not d:
            return str(b[0])
        terms = [str(t) + ("*n" + str(d - i) if i < d else "") for i, t in enumerate(b) if t]
        return "(" + "+".join(terms).replace("+-", "-") + ")"

    def term(a, b):
        if a.kind == 1:
            v = "E" + str(a.index)
        elif a.kind == 2:
            v = f"T{a.index}(n{a.var}{a.offset:+d},{show(a.base)})"
        elif not a.base:
            return coefficient(b)
        else:
            v = "w" if a.base == ONE else "w^(" + show(a.base) + ")"
        return v if b == UNIT else v + "*" + coefficient(b)

    return "+".join(term(a, b) for a, b in x) or "0"
