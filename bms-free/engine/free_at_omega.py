"""Two-row projection comparison with D = epsilon_omega and D * omega.

The feedback test needs only one finite-index epsilon weight selected
from the opened increment. See free-at-omega.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache
from free_bms import Row, fmt, parse, validate
from free_decide import opened, passive
from free_finite import feedback, FIRST, effective
from free_grade import grade, HIGH as UNBOUNDED
from free_omega_towers import ONE, epsilon, mul_power
from free_frontier import earliest
from free_grade import projection as small
from arithmetic import plus as add_rows

ZERO, LOW, AT, MID, TIMES, HIGH = range(6)
D = ((0, 0), (1, 1), (2, 0))
DW = D + ((1, 0),)


def plus(a, b):
    if not b:
        return a
    if a >= TIMES:
        return HIGH
    if b >= TIMES:
        return b
    if a >= AT:
        return MID
    return b


def raise_packets(p, d):
    """O_d(P) with an unreferenced L_e^d after each packet head e."""
    q = []
    addr = [0, 0]
    marks = set()
    w = []
    for f, g in p[1:]:
        a = len(q) + 1
        addr.append(a)
        if f == 1:
            marks.add(a)
        q.append((addr[f], addr[g]))
        w.append(ONE)
        if g == 1:
            q.append((a, 0))
            w.append(d)
    return tuple(q), tuple(w), frozenset(marks)


@lru_cache(40000)
def series(p, m, b=0):
    result = ZERO
    if m:
        for j in range(b + 1, len(p) + 1):
            k = frozenset(i for i in m if i <= j)
            result = plus(result, step(p[:j], k))
            if result == HIGH:
                return HIGH
    return result


@lru_cache(40000)
def active(p):
    """Classes of Y and its exponent increment for an ordinary final control."""
    q = opened(p)
    x = grade(p[:-1], FIRST)
    if feedback(p):
        if x == UNBOUNDED:
            return HIGH, HIGH
        i = grade(q.table, q.marks, q.boundary).strict
        if i == UNBOUNDED.strict:
            return HIGH, HIGH
        from free_finite import step as below

        d = epsilon(i)
        u = below(*raise_packets(p, d), i + 1, 1)
        target = mul_power(d, ONE)
        assert u is None or u >= target, (p, x, i, u)
        s = AT if u == target else HIGH
        return s, s
    t = step(q.table, q.marks)
    if t > AT:
        return HIGH, HIGH
    return (HIGH if x == UNBOUNDED else t), t


@lru_cache(50000)
def step(p, m):
    if not m:
        return ZERO
    n = len(p)
    f, g = p[-1]
    if not (f or g):
        return LOW if n in m else ZERO
    a, r = earliest(p, n - 1)
    first = a + int(r > 1)
    if first > max(m):
        return ZERO
    if a > 1:
        q = ((0, 0),) + tuple((i - a + 1 if i else 0, j - a + 1 if j else 0) for i, j in p[a:])
        s = frozenset(i - a + 1 for i in m if i >= first)
        return step(q, s)
    if r > 1:
        u = passive(p, m - FIRST)
        return series(u.table, u.marks, u.boundary)
    if (f, g) == (1, 0):
        k = series(p[:-1], m)
        return LOW if k < AT else TIMES if k < TIMES else HIGH
    if grade(p, m, n - 1) != UNBOUNDED:
        return LOW
    if g == 1:
        s = FIRST if m == FIRST else m | {1, n}
        q = p[:-1] + ((0, 0), (f, 0))
        return HIGH if grade(q, s) == UNBOUNDED else AT
    y, t = active(p)
    if m == FIRST:
        return y
    if t > AT or (1 in m and y > AT):
        return HIGH
    v = m - FIRST
    if grade(p[:-1], v - {n}) == UNBOUNDED:
        return HIGH
    if y > AT and effective(p, v):
        return HIGH
    u = opened(p, v, gap=True)
    k = step(u.table, u.marks)
    return HIGH if k > AT else AT


def classify(p: Row, marks=None, b: int = 0):
    if p and validate(p) != 2:
        raise ValueError("expected a two-row table")
    if not 0 <= b <= len(p):
        raise ValueError("invalid boundary")
    if marks is None:
        marks = (i for i, c in enumerate(p, 1) if not c[0])
    m = frozenset(marks)
    if any(i < 1 or i > len(p) or p[i - 1][0] for i in m):
        raise ValueError("marks must select low zeros")
    return series(p, m, b)


def compare(p: Row, marks=None, b: int = 0):
    a = classify(p, marks, b)
    return (a > AT) - (a < AT)


def projection(p: Row, marks, b: int = 0):
    """Return the exact increment through epsilon_omega * omega."""
    m = frozenset(marks)
    a = classify(p, m, b)
    if a == HIGH:
        return None
    if a == ZERO:
        return ()
    if a == LOW:
        return small(p, m, b)
    if a == AT:
        return D
    if a == TIMES:
        return DW
    out = ()
    for j in range(b + 1, len(p) + 1):
        s = frozenset(i for i in m if i <= j)
        z = step(p[:j], s)
        if z == ZERO:
            continue
        assert z in (LOW, AT)
        y = D if z == AT else small(p[:j], s, j - 1)
        assert y is not None
        out = add_rows(out, y)
    return out


def normalize(p: Row):
    return projection(p, {i for i, c in enumerate(p, 1) if not c[0]})


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--marks", nargs="+", type=int)
    cli.add_argument("--boundary", type=int, default=0)
    a = cli.parse_args()
    try:
        p = parse(" ".join(a.columns))
        z = classify(p, a.marks, a.boundary)
        print(
            (
                "zero",
                "< epsilon_omega",
                "= epsilon_omega",
                "between epsilon_omega and epsilon_omega * omega",
                "= epsilon_omega * omega",
                "> epsilon_omega * omega",
            )[z]
        )
        if z != HIGH:
            m = a.marks if a.marks is not None else {i for i, c in enumerate(p, 1) if not c[0]}
            print(fmt(projection(p, m, a.boundary)) or "0")
    except ValueError as e:
        cli.error(str(e))
