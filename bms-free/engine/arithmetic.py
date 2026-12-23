"""Ordinal arithmetic on standard parent-address tables of any finite height.

All functions take standard arguments except concat and graft. No rank oracle.
"""
from __future__ import annotations
from collections.abc import Iterable
from parents import Row, diagonal


def translate(row: Row, delta: int) -> Row:
    return tuple(tuple(x+delta if x else 0 for x in c) for c in row)


def concat(*rows: Row) -> Row:
    result = []
    for row in rows:
        result.extend(translate(row,len(result)))
    return tuple(result)


def graft(row: Row, program: Row, anchor: int=1) -> Row:
    """Substitute first-row links to anchor for all roots of program."""
    if not 1 <= anchor <= len(row):
        raise ValueError("invalid graft anchor")
    low = (anchor,) + (0,)*(len(row[0])-1)
    return row + tuple(c if c[0] else low for c in translate(program,len(row)))


def units(row: Row):
    """CNF summands, indexed locally from one."""
    if not row:
        return
    i = 0
    for j in range(1,len(row)):
        if not row[j][0]:
            yield translate(row[i:j],-i)
            i = j
    yield translate(row[i:],-i)


def head(row: Row) -> Row:
    for j in range(1,len(row)):
        if not row[j][0]:
            return row[:j]
    return row


def kernel(single: Row) -> Row:
    """1 or the greatest epsilon number at most the principal argument."""
    low = (1,)+(0,)*(len(single[0])-1)
    try:
        return single[:single.index(low)]
    except ValueError:
        return single


def split(single: Row) -> tuple[Row,Row]:
    k = kernel(single)
    n = len(k)
    return k, tuple(tuple(x-n if x>n else 0 for x in c) for c in single[n:])


def plus(a: Row, b: Row) -> Row:
    if not a or not b:
        return a or b
    first = head(b)
    n = 0
    for x in units(a):
        if x < first:
            break
        n += len(x)
    return concat(a[:n], b)


def ordinal_sum(rows: Iterable[Row]) -> Row:
    stack = []
    for r in rows:
        for x in units(r):
            while stack and stack[-1] < x:
                stack.pop()
            stack.append(x)
    return concat(*stack)


def log_head(a: Row) -> Row:
    """The exponent of the first summand, for nonzero a."""
    if not a:
        raise ValueError("log(0)")
    k,z = split(head(a))
    return plus(k,z) if len(k)>1 else z


def exp_omega(a: Row, height: int | None=None) -> Row:
    if not a:
        if not height:
            raise ValueError("need height for zero exponent")
        return diagonal(height,1)
    first = head(a)
    k = kernel(first)
    z = translate(a[len(k):],-len(k)) if len(k)>1 and first==k else a
    return graft(k,z)


def times_power(a: Row, b: Row) -> Row:
    """|a| times omega^|b|."""
    if not a or not b:
        return a
    return exp_omega(plus(log_head(a),b))


def times(a: Row, b: Row) -> Row:
    """Ordinal multiplication. Finite coefficient tails are retained."""
    if not a or not b:
        return ()
    gamma = log_head(a)
    return ordinal_sum(a if len(t)==1 else exp_omega(plus(gamma,log_head(t)))
                       for t in units(b))


def next_epsilon(a: Row, height: int | None=None) -> Row:
    """The least epsilon number strictly above |a|, height >= 2."""
    if a:
        height = len(a[0])
    if not height or height<2:
        raise ValueError("need two rows for an epsilon step")
    k = kernel(head(a)) if a else diagonal(height,1)
    return k+((1,1)+(0,)*(height-2),)
