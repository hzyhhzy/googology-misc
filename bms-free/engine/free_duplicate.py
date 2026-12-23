"""Duplicate a referenced interval, or undo the duplication.

Column bounds [a,b] and entry row r are one-based. See free-duplicate.zh-CN.md.
"""

from __future__ import annotations

from free_bms import Row, move, validate, parse, fmt


def incoming(p: Row, a: int, b: int) -> tuple[int, ...]:
    """Only the first column of the interval may receive later edges."""
    if not 1 <= a <= b < len(p):
        return ()
    rows = set()
    for c in p[b:]:
        for r, x in enumerate(c, 1):
            if a < x <= b:
                return ()
            if x == a:
                rows.add(r)
    return tuple(sorted(rows))


def allowed(p: Row, a: int, b: int) -> int:
    """Return the first possible row of entry, or zero if not applicable."""
    rows = incoming(p, a, b)
    if not rows or any(p[a - 1][rows[0] - 1 : rows[-1] - 1]):
        return 0
    return rows[0]


def put(p: Row, a: int, b: int, r: int) -> Row:
    """Assumes a checked interval. Also used to test the last unused copy."""
    head = (0,) * (r - 1) + p[a - 1][r - 1 :]
    return p[:b] + (head,) + tuple(move(c, a, b + 1 - a) for c in p[a:])


def duplicate(p: Row, a: int, b: int) -> Row | None:
    if r := allowed(p, a, b):
        return put(p, a, b, r)


def expose(p: Row, first: int, end: int):
    """Move all references from the suffix out of (first,end].

    Each accepted duplication can introduce links only to earlier targets
    of this interval. The maximum pending target strictly decreases.
    """
    if not 1 <= first <= end <= len(p):
        raise ValueError("invalid prefix interval")
    copies = []
    while True:
        a = max((t for c in p[end:] for t in c if t <= end), default=0)
        if a <= first:
            return p, tuple(copies)
        q = duplicate(p, a, end)
        if not q:
            return
        assert not copies or a < copies[-1]
        copies.append(a)
        p = q


def copies(p: Row):
    """Enumerate allowed intervals with an extra copy introduced."""
    for b in range(1, len(p)):
        # The first column must be the rightmost later target up to b.
        a = max((x for c in p[b:] for x in c if x <= b), default=0)
        if q := duplicate(p, a, b):
            yield q, (a, b)


def remove(p: Row, a: int, b: int) -> Row | None:
    """Fold two adjacent occurrences and redirect all later references."""
    w = b + 1 - a
    if not 1 <= a <= b or b + w >= len(p):
        return None
    if any(a <= x <= b for c in p[b + w :] for x in c):
        return None
    q = p[:b] + tuple(move(c, b + 1, -w) for c in p[b + w :])
    if duplicate(q, a, b) == p:
        return q


def folds(p: Row):
    for end in range(2, len(p)):
        v = max((x for c in p[end:] for x in c if x <= end), default=0)
        if not v:
            continue
        a = 2 * v - end - 1
        if q := remove(p, a, v - 1):
            yield q, (a, v - 1)


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    for fn in (copies, folds):
        for q, ab in fn(p):
            print(fn.__name__, ab, fmt(q))
