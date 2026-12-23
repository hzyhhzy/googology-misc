"""Finite tables of unrestricted backwards parent addresses.

Rows are stored from low to high. Column and row numbers in the public
rules start at 1. A zero parent is absent, even when followed by a nonzero
one. Only parsing and printing are shared with the marked implementation.
"""
from __future__ import annotations
from collections.abc import Iterator
from itertools import product
from math import factorial
from parents import Column, Row, fmt, matrix_text, parse, control


def validate(p: Row) -> int:
    if not p:
        return 0
    h = len(p[0])
    if h < 1:
        raise ValueError("height is zero")
    for i, c in enumerate(p, 1):
        if len(c) != h:
            raise ValueError(f"column {i} has a different height")
        for r, a in enumerate(c, 1):
            if type(a) is not int or not 0 <= a < i:
                raise ValueError(f"out of range at column {i}, row {r}")
    return h


def tables(h: int, n: int, prefix: Row = ()) -> Iterator[Row]:
    """All (n!)**h tables or just the completions of a specified prefix."""
    if h < 1 or n < len(prefix):
        raise ValueError("positive height and compatible width required")
    if len(prefix) == n:
        yield prefix
    else:
        for c in product(range(len(prefix) + 1), repeat=h):
            yield from tables(h, n, prefix + (c,))


def move(c: Column, u: int, d: int) -> Column:
    return tuple(x if x < u else x + d for x in c)


def expand(p: Row, k: int, *, limit: int | None = None) -> Row:
    """The Lean BM.Table.expand rule, optionally truncated to a prefix."""
    if not p or k < 0 or limit is not None and limit < 0:
        raise ValueError("expected a nonempty table and nonnegative parameters")
    c = p[-1]
    m = control(c)
    if not m or not k or limit is not None and limit < len(p):
        return p[:-1][:limit]
    u = c[m-1]
    w = len(p) - u
    result = list(p[:-1])
    for j in range(k):
        if limit is not None and len(result) >= limit:
            break
        # The low rows of the seam refer to the PREVIOUS block.
        result.append(move(c[:m-1], u, j*w) + p[u-1][m-1:])
        for v in range(u, len(p)-1):
            if limit is not None and len(result) >= limit:
                break
            result.append(move(p[v], u, (j+1)*w))
    return tuple(result)


def turn(p: Row) -> Row:
    """Move the last live controller forward by one copy."""
    if not p or not (m := control(p[-1])):
        raise ValueError("turn requires a live last column")
    u = p[-1][m-1]
    return expand(p, 1) + (move(p[-1], u, len(p)-u),)


def restart(p: Row, s: int | None = None) -> Row:
    """Move one copy, inheriting the top run of external low addresses."""
    if not p or not (m := control(p[-1])):
        raise ValueError("restart requires a live last column")
    c = p[-1]
    u = c[m-1]
    smallest = max((i for i, x in enumerate(c[:m-1], 1) if x >= u), default=0) + 1
    if s is None:
        s = smallest
    if not smallest <= s <= m:
        raise ValueError("restart would drop an internal link or use a higher row")
    q = turn(p)
    return q[:-1] + (q[-1][:s-1] + (len(p),) + (0,)*(len(c)-s),)


def compact_rows(p: Row) -> Row:
    """Delete globally empty rows. Preserve one row on a nonempty zero table."""
    if not p:
        return ()
    active = [r for r in range(len(p[0])) if any(c[r] for c in p)] or [0]
    return tuple(tuple(c[r] for r in active) for c in p)


def marked(p: Row) -> bool:
    """Assume backwards addresses. No nearest-parent condition."""
    for i, c in enumerate(p, 1):
        if any(x < 0 or x >= i for x in c):
            return False
        for r, goal in enumerate(c[1:]):
            if goal:
                x = i
                while x > goal:
                    x = p[x-1][r]
                if x != goal:
                    return False
    return True


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--expand", type=int)
    cli.add_argument("--restart", action="store_true")
    cli.add_argument("--turn", action="store_true")
    args = cli.parse_args()
    try:
        p = parse(" ".join(args.columns))
        h = validate(p)
        if args.turn:
            p = turn(p)
        if args.restart:
            p = restart(p)
        if args.expand is not None:
            p = expand(p, args.expand)
        print(matrix_text(p))
    except ValueError as e:
        cli.error(str(e))
