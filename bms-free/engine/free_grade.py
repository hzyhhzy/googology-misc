"""Classify arbitrary two-row projections at every finite epsilon index.

A Grade gives the least indices i,j with value < epsilon_i and <= epsilon_j.
Both are infinity exactly for a value >= epsilon_omega. See free-finite.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache
from math import inf
from typing import NamedTuple

from free_bms import Row, parse, fmt, validate
from free_decide import passive, opened
from free_finite import FIRST, effective, feedback, mixed
from free_frontier import earliest, start


class Grade(NamedTuple):
    strict: int | float
    weak: int | float

    def compare(self, i):
        if i < 0:
            raise ValueError("negative epsilon index")
        if self.strict <= i:
            return -1
        return int(self.weak > i)


def regular(i):
    return Grade(i, i)


LOW = regular(0)
HIGH = regular(inf)


@lru_cache(50000)
def series(p, weights, m, b=0):
    result = LOW
    if not m:
        return LOW
    for j in range(b + 1, len(p) + 1):
        s = frozenset(i for i in m if i <= j)
        if s and max(s) >= start(p[:j], j - 1):
            z = step(p[:j], weights[:j], s)
            result = max(regular(result.strict), z)
            if result == HIGH:
                break
    return result


@lru_cache(32768)
def closing(p, weights):
    f, g = p[-1]
    assert f and g == 1
    q = p[:-1] + ((f, 0),)

    def test(i):
        return step(q, weights[:-1] + (i,), FIRST).strict

    b = test(0)
    if b == inf:
        return HIGH
    a = test(b + 1)
    assert a >= b + 1
    return HIGH if a > b + 1 else Grade(b + 1, b)


@lru_cache(32768)
def active(p, weights):
    if p[-1][1] == 1:
        y = closing(p, weights)
        return y, y
    if feedback(p):
        return HIGH, HIGH
    q = opened(p)
    w = step(q.table, weights[1:], q.marks)
    x = series(p[:-1], weights[:-1], FIRST)
    return max(regular(x.strict), w), w


@lru_cache(50000)
def step(p, weights, m):
    if not m:
        return LOW
    n = len(p)
    f, g = p[-1]
    if not (f or g):
        return regular(weights[-1]) if n in m else LOW
    a, r = earliest(p, n - 1)
    first = a + int(r > 1)
    if first > max(m):
        return LOW
    if a > 1:
        q = ((0, 0),) + tuple((i - a + 1 if i else 0, j - a + 1 if j else 0) for i, j in p[a:])
        s = frozenset(i - a + 1 for i in m if i >= first)
        return step(q, weights[a - 1 :], s)
    if r > 1:
        u = passive(p, m - FIRST)
        w = tuple(weights[i - 1] if i else 0 for i in u.origin[1:])
        return series(u.table, w, u.marks, u.boundary)
    assert not weights[0]
    if (f, g) == (1, 0):
        old = series(p[:-1], weights[:-1], m)
        return regular(max(old.strict, weights[-1]))

    y, w = active(p, weights)
    if m == FIRST:
        return y
    v = m - FIRST
    hit = effective(p, v)
    out = y if 1 in m or hit else w
    if out == HIGH:
        return HIGH
    old = series(p[:-1], weights[:-1], v - {n})
    if old == HIGH:
        return HIGH
    q, u, ms = mixed(p, weights, v, y.weak if hit else 0, 0)
    k = step(q, u, frozenset.union(*ms))
    return max(out, regular(old.strict), k)


def grade(p: Row, marks=None, b: int = 0):
    if p and validate(p) != 2:
        raise ValueError("expected a two-row table")
    if not 0 <= b <= len(p):
        raise ValueError("invalid boundary")
    if marks is None:
        marks = (i for i, c in enumerate(p, 1) if not c[0])
    m = frozenset(marks)
    if any(i < 1 or i > len(p) or p[i - 1][0] for i in m):
        raise ValueError("marks must select low zeros")
    return series(p, (0,) * len(p), m, b)


def projection(p: Row, marks, b: int = 0):
    from free_finite import projection as below
    from free_omega_towers import encode, epsilon

    m = frozenset(marks)
    i, j = grade(p, m, b)
    if i == inf:
        return None
    if i > j:
        return encode(epsilon(j))
    q = below(p, m, b, index=i)
    assert q is not None, (p, m, b, i, j)
    return q


def normalize(p: Row):
    return projection(p, {i for i, c in enumerate(p, 1) if not c[0]})


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--marks", nargs="+", type=int)
    cli.add_argument("--boundary", type=int, default=0)
    cli.add_argument("--grade-only", action="store_true")
    a = cli.parse_args()
    try:
        p = parse(" ".join(a.columns))
        m = a.marks if a.marks is not None else {i for i, c in enumerate(p, 1) if not c[0]}
        i, j = grade(p, m, a.boundary)
        print(
            ">= epsilon_omega"
            if i == inf
            else (
                "= epsilon_" + str(j)
                if i > j
                else (
                    "epsilon_" + str(i - 1) + " < value < epsilon_" + str(i) if i else "< epsilon_0"
                )
            )
        )
        if i != inf and not a.grade_only:
            q = projection(p, m, a.boundary)
            print(fmt(q) or "0")
    except ValueError as e:
        cli.error(str(e))
