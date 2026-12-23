"""Upper bounds via a local, increasing injection of rows.

For the proof and the search space see free-row-le.zh-CN.md.
Row and column addresses here are one-based. No marked condition is needed.
"""

from __future__ import annotations

from collections import deque
from itertools import combinations, product
from typing import NamedTuple

from free_bms import Row, fmt, parse, validate
from free_rows import schedule as match_rows

Tag = tuple[int, int]
Assignment = dict[Tag, int]


class Constraints(NamedTuple):
    source: Row
    tags: tuple[Tag, ...]
    possible: list[set[Tag]]
    bounds: tuple[tuple[Tag, Tag, int], ...]

    def fits(self, x: Assignment) -> bool:
        return all(x[e] + d <= x[f] for e, f, d in self.bounds)

    def build(self, x: Assignment) -> Row:
        q = [[0] * len(c) for c in self.source]
        for (i, r), s in x.items():
            q[i - 1][s - 1] = self.source[i - 1][r - 1]
        return tuple(map(tuple, q))

    def least(self, q: Row | None = None) -> Assignment | None:
        """Least assignment with tags at their required addresses, if one exists."""
        p = self.source
        if q is not None and (len(q) != len(p) or any(len(c) != len(t) for c, t in zip(p, q))):
            return None
        increase = {e: [] for e in self.tags}
        for e, f, d in self.bounds:
            increase[e].append((f, d))
        x = {e: 1 for e in self.tags}
        todo = deque(self.tags)
        while todo:
            e = todo.popleft()
            i, r = e
            if q is not None:
                while x[e] <= len(p[i - 1]) and q[i - 1][x[e] - 1] != p[i - 1][r - 1]:
                    x[e] += 1
            if x[e] > len(p[i - 1]):
                return None
            for f, d in increase[e]:
                if x[f] < x[e] + d:
                    x[f] = x[e] + d
                    todo.append(f)
        return x

    def witness(self, q: Row):
        x = self.least(q)
        if x is None:
            return None
        p = self.source
        d = [[x.get((i, r), 0) for r in range(1, len(c) + 1)] for i, c in enumerate(p, 1)]
        edges = [
            (j, (r, (x[i, r], p[i - 1][r - 1])))
            for j, a in enumerate(self.possible)
            for i, r in sorted(a)
        ]
        return p, (q, (d, edges))

    def assignments(self):
        """All solutions of the inequalities without additional cells."""
        choices = (combinations(range(1, len(c) + 1), sum(bool(t) for t in c)) for c in self.source)
        for sets in product(*choices):
            x = dict(zip(self.tags, (s for col in sets for s in col)))
            if self.fits(x):
                yield x


def constraints(p: Row) -> Constraints:
    return from_possible(p, match_rows(p).possible)


def from_possible(p: Row, possible: list[set[Tag]]) -> Constraints:
    """Use a precomputed propagation of the positive cells across labels."""
    tags = tuple((i, r) for i, c in enumerate(p, 1) for r, x in enumerate(c, 1) if x)
    bounds = set()
    for e, f in zip(tags, tags[1:]):
        if e[0] == f[0]:
            bounds.add((e, f, 1))
    for e in tags:
        i, r = e
        for f in possible[p[i - 1][r - 1]]:
            if f[1] >= r:
                bounds.add((e, f, 0))
    return Constraints(p, tags, possible, tuple(sorted(bounds)))


def compact(p: Row) -> Row:
    c = constraints(p)
    x = c.least()
    assert x is not None
    return c.build(x)


def alternatives(p: Row):
    c = constraints(p)
    for x in c.assignments():
        q = c.build(x)
        if q != p:
            yield q


def witness(p: Row, q: Row):
    validate(p)
    validate(q)
    return constraints(p).witness(q)


def verified(p: Row, q: Row) -> bool:
    import json
    from pathlib import Path
    import sys

    data = witness(p, q)
    if data is None:
        return False
    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    try:
        import build
    finally:
        sys.path.pop(0)
    (value,) = build.run("RowLEProbe", json.dumps(data) + "\n")
    return json.loads(value) is True


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("source")
    cli.add_argument("target", nargs="?")
    cli.add_argument("--lean", action="store_true")
    opts = cli.parse_args()
    p = parse(opts.source)
    q = parse(opts.target) if opts.target else compact(p)
    ok = verified(p, q) if opts.lean else witness(p, q) is not None
    print(f"{fmt(p)} <= {fmt(q)}" if ok else "UNKNOWN")
