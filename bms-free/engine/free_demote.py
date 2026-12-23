"""Lower selected top-row controls by one row for a rank upper bound.

The marked set must contain all its incoming top-row edges. An overwritten
positive parent is allowed only if it survives every possible seam. See
free-demote.zh-CN.md. Choices are one-based column numbers.
"""

from __future__ import annotations

from itertools import combinations

from free_bms import Row, validate, parse, fmt
from free_bounds import safe


def replacement(p: Row, chosen: frozenset[int]) -> Row:
    return tuple(c[:-2] + (c[-1], 0) if i in chosen else c for i, c in enumerate(p, 1))


def certified(p: Row, chosen) -> Row | None:
    """Return the particular upper endpoint if all inequalities hold."""
    if not p or len(p[0]) < 2:
        return None
    flags = frozenset(chosen)
    if not flags or any(not 1 <= i <= len(p) or not p[i - 1][-1] for i in flags):
        return None
    if any(c[-1] in flags and j not in flags for j, c in enumerate(p, 1)):
        return None

    upper = replacement(p, flags)
    supports = {}
    for j in flags:
        low = p[j - 1][-2]
        if not low:
            continue
        if low not in supports:
            supports[low] = safe(upper, low)
        targets = supports[low]
        # A copy of j can pass this same lower slot to the next marked
        # control. Each possible recipient must pass the strict check.
        while j in flags:
            target = p[j - 1][-1]
            if low >= target or target not in targets:
                return None
            j = target
    return upper


def least(p: Row, chosen) -> Row | None:
    """Least upper table satisfying the comparison for these high controls.

    A demand a at j means that the new penultimate parent at j has to
    reach a safely. For two simultaneous demands a < b, b itself has to
    reach a safely. Propagate that condition to every high descendant of b.
    """
    if not p or len(p[0]) < 2:
        return None
    flags = frozenset(chosen)
    if not flags or any(not 1 <= i <= len(p) or not p[i - 1][-1] for i in flags):
        return None
    n = len(p)
    high = [0] + [0 if i in flags else c[-1] for i, c in enumerate(p, 1)]
    if any(v in flags for v in high):
        return None
    descendants = [set() for _ in range(n + 1)]
    for j in range(1, n + 1):
        v = j
        while v:
            descendants[v].add(j)
            v = high[v]

    want = [set()] + [{c[-1] if i in flags else c[-2]} - {0} for i, c in enumerate(p, 1)]
    for j in flags:
        a = p[j - 1][-2]
        while a and j in flags:
            if p[j - 1][-1] <= a:
                return None
            want[j].add(a)
            j = p[j - 1][-1]

    pending = {i for i in range(1, n + 1) if len(want[i]) > 1}
    while pending:
        i = pending.pop()
        b = max(want[i])
        if i in flags and b != p[i - 1][-1]:
            return None
        smaller = want[i] - {b}
        for j in descendants[b]:
            if not smaller <= want[j]:
                want[j].update(smaller)
                if len(want[j]) > 1:
                    pending.add(j)

    return tuple(c[:-2] + (max(want[i], default=0), high[i]) for i, c in enumerate(p, 1))


def witness(p: Row, q: Row):
    """Build the two finite pair lists for FreeDemoteCert.test.

    The Lean predicate checks every rule independently, including the
    constraints on p and q. A witness produced for a bad q can be rejected.
    """
    roots = {a[-2] for a in p if a[-2]}
    supports = [(a, j) for a in sorted(roots) for j in sorted(safe(q, a))]
    carry = set()
    flags = {i for i, (c, d) in enumerate(zip(p, q), 1) if c[-1] != d[-1]}
    for i in flags:
        a = p[i - 1][-2]
        while a and i in flags:
            i = p[i - 1][-1]
            carry.add((a, i))
    return p, (q, (supports, sorted(carry)))


def eligible(p: Row):
    """Group each possible top control with its forced descendants."""
    if not p or len(p[0]) < 2:
        return {}
    groups = {}
    blocked = set()
    for j, c in enumerate(p, 1):
        i = j
        while target := p[i - 1][-1]:
            if c[-2] >= target:
                blocked.add(i)
            groups.setdefault(i, set()).add(j)
            i = target
    return {i: frozenset(s) for i, s in groups.items() if not blocked.intersection(s)}


def choices(p: Row, *, exhaustive=False):
    """Enumerate every small family and selected families for wide inputs."""
    groups = tuple(eligible(p).values())
    if not groups:
        return
    seen = set()
    sizes = range(1, len(groups) + 1) if exhaustive or len(groups) <= 6 else (1, len(groups))
    for size in sizes:
        for subset in combinations(groups, size):
            flags = frozenset().union(*subset)
            if flags in seen:
                continue
            seen.add(flags)
            q = least(p, flags)
            if q:
                yield q, tuple(sorted(flags))


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    for q, flags in choices(p):
        print(flags, fmt(q))
