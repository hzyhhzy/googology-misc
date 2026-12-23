"""Certificates for shortening parents on any row of a backwards table.
See free-guard.zh-CN.md. Row numbers in this module are one-based.
"""

from __future__ import annotations
from collections import defaultdict
from functools import lru_cache
from typing import NamedTuple
from free_bms import Row, Column, validate, parse, fmt
from free_bounds import ancestor, safe
from free_guard_pairs import project


def blank(c: Column) -> Column:
    return tuple(-abs(x) for x in c)


def labels(n: int, a: int) -> Column:
    return tuple(-i if i < a else i for i in range(n + 1))


def profiles(p: Row, r: int, t: Column):
    for v, c in enumerate(p, 1):
        yield t[v], tuple(t[x] for x in c[r - 1 :])


class Guard(NamedTuple):
    row: int
    anchor: int
    records: frozenset[tuple[int, Column]]
    keep: frozenset[int]

    def valid(self, p: Row, a: int, t: Column) -> bool:
        """Does this labelling of an actual descendant use the certificate?"""
        if len(t) != len(p) + 1 or t[0] or t.count(self.anchor) != 1:
            return False
        return (
            t[a] == self.anchor
            and all(x < 0 for x in t[1:a])
            and all(t[1:])
            and all(item in self.records for item in profiles(p, self.row, t))
        )

    def proves(self, p: Row, a: int, b: int, t: Column) -> bool:
        return t[b] in self.keep and self.valid(p, a, t)


def certify(p: Row, r: int, a: int) -> Guard:
    """Compute the least set of column records closed under seams.

    A record consists of a signed origin and the signed targets from row r
    upwards. At a matched seam the lower part comes from the controller.
    """
    h = validate(p)
    if not 1 <= r <= h or not 1 <= a <= len(p):
        raise ValueError("missing row or anchor")
    todo = list(profiles(p, r, labels(len(p), a)))
    seen = set()
    heads = defaultdict(set)
    tails = defaultdict(set)
    while todo:
        v, c = todo.pop()
        if (v, c) in seen:
            continue
        seen.add((v, c))
        if v > 0 or any(x > 0 for x in c):
            todo.append((-abs(v), blank(c)))
        for j in range(1, len(c)):
            w = c[j]
            if w:
                front = c[:j]
                if front not in heads[j, w]:
                    heads[j, w].add(front)
                    for back in tails[j, w]:
                        if w == a:
                            todo.append((-a, front + back))
                            todo.append((a, blank(front) + back))
                        else:
                            todo.append((w, front + back))
            back = c[j:]
            if back not in tails[j, v]:
                tails[j, v].add(back)
                for front in heads[j, v]:
                    if v == a:
                        todo.append((-a, front + back))
                        todo.append((a, blank(front) + back))
                    else:
                        todo.append((v, front + back))
    keep = set(range(a, len(p) + 1))
    while True:
        bad = {v for v, c in seen if v > a and c[0] not in keep}
        if not (bad & keep):
            return Guard(r, a, frozenset(seen), frozenset(keep))
        keep -= bad


@lru_cache(4096)
def protected(p: Row, r: int, a: int) -> frozenset[int]:
    if r == len(p[0]):
        return frozenset(i for i in range(a, len(p) + 1) if ancestor(p, i, r - 1, a))
    if r == len(p[0]) - 1:
        return frozenset(safe(p, a))
    return project(p, r, a).keep


def covers(p: Row, q: Row, embedding: tuple[int, ...] | None = None) -> bool:
    """A sufficient condition for N(p) <= N(q). Include 0 in a custom embedding."""
    if not p:
        return embedding is None or embedding == (0,)
    if not q or len(p[0]) != len(q[0]):
        return False
    t = embedding if embedding is not None else tuple(range(len(p) + 1))
    if len(t) != len(p) + 1 or t[0] != 0 or t[-1] > len(q) or any(i >= j for i, j in zip(t, t[1:])):
        return False
    for i, c in enumerate(p, 1):
        for r, v in enumerate(c, 1):
            if v:
                b = q[t[i] - 1][r - 1]
                if b != t[v] and (b < t[v] or b not in protected(q, r, t[v])):
                    return False
    return True


def shorten_inner(p: Row):
    for r in range(1, len(p[0]) - 1):
        for i, c in enumerate(p):
            b = c[r - 1]
            while b:
                b = p[b - 1][r - 1]
                if b and c[r - 1] in protected(p, r, b):
                    yield p[:i] + (c[: r - 1] + (b,) + c[r:],) + p[i + 1 :], i + 1, (r, b)


def raise_inner(p: Row):
    for r in range(1, len(p[0]) - 1):
        for i, c in enumerate(p):
            a = c[r - 1]
            for b in range(a + 1, i + 1):
                if a and not ancestor(p, b, r - 1, a):
                    continue
                q = p[:i] + (c[: r - 1] + (b,) + c[r:],) + p[i + 1 :]
                if not a or b in protected(q, r, a):
                    yield q, i + 1, (r, b)


def witness(p: Row, q: Row, embedding: tuple[int, ...] | None = None, *, paired=False):
    """Give the data for FreeGuardProbe or FreeGuardPairsProbe. None means no comparison."""
    t = embedding if embedding is not None else tuple(range(len(p) + 1))
    if not covers(p, q, t):
        return None

    def code(x):
        return 2 * abs(x) + int(x > 0)

    books = {}
    for i, c in enumerate(p, 1):
        for r, v in enumerate(c, 1):
            a, b = t[v], q[t[i] - 1][r - 1]
            if a and a != b and (r, a) not in books:
                if paired:
                    g = project(q, r, a)
                    head = len(q[0]) + 1
                    entries = [(s, (j, (code(x), code(y)))) for s, j, x, y in sorted(g.pairs)]
                    states = set(labels(len(q), a)[1:]) | set(range(-len(q), 0))
                    entries.extend((head, (head, (code(y), code(y)))) for y in sorted(states))
                else:
                    g = certify(q, r, a)
                    entries = [
                        (code(y), (0,) * r + tuple(map(code, d))) for y, d in sorted(g.records)
                    ]
                assert b in g.keep
                books[r, a] = (entries, sorted(map(code, g.keep)))
    return p, (q, (t, list(books.values())))


def marked_lower(p: Row) -> Row:
    """Largest lower marked table among comparisons accepted by covers()."""
    if not p:
        return ()
    t = [[0] * len(p[0]) for _ in p]
    for i, c in enumerate(p):
        t[i][0] = c[0]
        for r, b in enumerate(c[1:], 2):
            a = t[i][r - 2]
            while a and (a > b or (a < b and b not in protected(p, r, a))):
                a = t[a - 1][r - 2]
            t[i][r - 1] = a
    return tuple(map(tuple, t))


def sandwich(p: Row):
    """Export lower evidence and a path into the least marked upper table."""
    from free_bounds import closure

    a = marked_lower(p)
    c = closure(p)
    _, (_, (t, e)) = witness(a, p, paired=True)
    return p, (a, (c, (t, (t, e))))


def verified_bounds(p: Row) -> Row | None:
    """Generate both endpoints, then run the Lean checks and the verified normalizer."""
    import json
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    try:
        import build
    finally:
        sys.path.pop(0)
    validate(p)
    if not p:
        return ()
    data = json.dumps(sandwich(p)) + "\n"
    (row,) = build.run("BoundsProbe", data)
    out = json.loads(row)
    return None if out is None else tuple(map(tuple, out))


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--bounds", action="store_true", help="show the two marked endpoints")
    cli.add_argument(
        "--lean", action="store_true", help="check the endpoints and normalize in Lean"
    )
    opts = cli.parse_args()
    q = parse(" ".join(opts.columns))
    validate(q)
    if opts.bounds:
        from free_bounds import closure

        print("lower", fmt(marked_lower(q)))
        print("upper", fmt(closure(q)))
    if opts.lean:
        answer = verified_bounds(q)
        print("UNKNOWN" if answer is None else fmt(answer))
    if not (opts.lean or opts.bounds):
        for p, i, (r, b) in shorten_inner(q):
            assert covers(p, q)
            print(f"column {i}, row {r} to {b}", fmt(p))
