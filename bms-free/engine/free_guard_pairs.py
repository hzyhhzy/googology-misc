"""Pair projections for unrestricted row guards. See free-guard.zh-CN.md."""

from __future__ import annotations
from collections import defaultdict
from typing import NamedTuple
from free_bms import Row, validate

# Entries (s,t,x,y) mean there is a lower parent x in row s and an
# upper parent y in row t. Row h+1 stores the label of the column itself.
Pair = tuple[int, int, int, int]


class Pairs(NamedTuple):
    row: int
    anchor: int
    pairs: frozenset[Pair]
    keep: frozenset[int]


def project(p: Row, r: int, a: int) -> Pairs:
    h = validate(p)
    if not 1 <= r <= h or not 1 <= a <= len(p):
        raise ValueError("missing row or anchor")
    head = h + 1
    active = tuple(-v if v < a else v for v in range(len(p) + 1))
    todo = []
    for v, c in enumerate(p, 1):
        for s in range(r, head):
            x = active[c[s - 1]]
            for t in range(s + 1, head + 1):
                y = active[v if t == head else c[t - 1]]
                todo.append((s, t, x, y))
    seen = set()
    incoming = defaultdict(set)
    available = defaultdict(set)

    def merge(s, t, x, y, v):
        if v == a:
            todo.append((s, t, x, -abs(y)))
            todo.append((s, t, -abs(x), y))
        else:
            todo.append((s, t, x, y))

    while todo:
        s, t, x, y = todo.pop()
        if (s, t, x, y) in seen:
            continue
        seen.add((s, t, x, y))
        if x > 0 or y > 0:
            todo.append((s, t, -abs(x), -abs(y)))
        if t == head:
            # A host with label y can supply parent x at row s,
            # following a splice at any row k <= s.
            available[y].add((s, x))
            for i, k, w in incoming[y]:
                if k <= s:
                    merge(i, s, w, x, y)
        elif y:
            # The controller's row t can hand x in row s to a y host.
            incoming[y].add((s, t, x))
            merge(s, head, x, y, y)
            for j, z in available[y]:
                if t <= j:
                    merge(s, j, x, z, y)
    keep = set(range(a, len(p) + 1))
    while True:
        bad = {v for s, t, x, v in seen if t == head and s == r and v > a and x not in keep}
        if not (bad & keep):
            break
        keep -= bad
    return Pairs(r, a, frozenset(seen), frozenset(keep))


def project_records(h, r, records):
    pairs = set()
    for v, c in records:
        for s in range(r, h + 1):
            for t in range(s + 1, h + 2):
                pairs.add((s, t, c[s - r], v if t == h + 1 else c[t - r]))
    return frozenset(pairs)
