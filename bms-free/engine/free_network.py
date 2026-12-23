"""Prove a rank by comparing several intermediate backwards tables.

free-network.zh-CN.md describes the finite search. A Route stores only
instructions, with no proposed rank. Replaying recovers every witness.
"""

from __future__ import annotations
from collections import defaultdict, deque
from functools import lru_cache
from itertools import groupby
from math import comb, prod
from pathlib import Path
from typing import NamedTuple
import json
import sys

from free_bms import Row, control, expand, fmt, marked, parse, tables, turn, validate
import free_bounds, free_deferred, free_demote, free_envelope
import free_guard, free_return, free_row_le, free_rows, free_stream
from marked_fast import solve as normalize_marked

LOWER = (
    (free_bounds.lower, "inject"),
    (free_bounds.shorten, "guard"),
    (free_bounds.shorten_top, "guard"),
    (free_guard.shorten_inner, "guard"),
)
UPPER = (free_bounds.raise_one, free_bounds.raise_top, free_guard.raise_inner)


@lru_cache(16384)
def canonical(p: Row):
    return normalize_marked(p).answer


def options(p: Row, *, complete=True, turns=False, both=False):
    """Directed certified comparisons involving p. No rank evaluation."""
    if not p:
        return
    h = len(p[0])
    s = free_rows.compress(p)
    if s != p:
        yield p, s, "row"
        yield s, p, "row-back"
    if complete:
        for s in free_row_le.alternatives(p):
            yield p, s, "inject"
    else:
        s = free_row_le.compact(p)
        if s != p:
            yield p, s, "inject"
    for s in free_stream.alternatives(p, complete=complete):
        yield p, s, "stream"
    for op, label in LOWER:
        for q, i, r in op(p):
            yield q, p, label
    if both:
        for op in UPPER:
            for q, i, r in op(p):
                yield p, q, "guard"
    if h > 1:
        for q, flags in free_demote.choices(p):
            yield p, q, "demote"
    q = free_bounds.closure(p)
    if q != p and free_deferred.witness(q, p) is not None:
        yield q, p, "deferred"
    if turns and control(p[-1]):
        t = turn(p)
        yield p, t, "turn"
        yield t, p, "turn-back"
        yield expand(p, 1), p, "term1"


def payload(p: Row, q: Row, rule: str):
    """Recreate finite evidence for N(p) <= N(q). Reject stale routes."""
    if rule in ("row", "row-back"):
        a, b = (p, q) if rule == "row" else (q, p)
        m = free_rows.schedule(a)
        if m.result() == b:
            return rule, m.certificate()[1][1]
    if rule == "inject":
        if d := free_row_le.witness(p, q):
            return rule, d[1][1]
    if rule == "stream":
        if d := free_stream.witness(p, q):
            return rule, d[1][1]
    if rule == "guard":
        if d := free_guard.witness(p, q, paired=True):
            return rule, d[1][1]
    if rule == "demote":
        for a, flags in free_demote.choices(p):
            if q == a:
                return rule, free_demote.witness(p, q)[1][1]
    if rule == "return":
        if m := free_return.find(p, q):
            return rule, tuple(m)
    if rule == "deferred":
        if free_deferred.witness(p, q) is not None:
            return rule, tuple(range(len(p) + 1))
    if rule == "path":
        if (marked(p) or marked(q)) and free_bounds.contained(p, q):
            return rule, tuple(range(len(p) + 1))
    if rule == "turn" and turn(p) == q or rule == "turn-back" and turn(q) == p:
        return rule, None
    if (
        rule == "ceil"
        and free_bounds.closure(p) == q
        or rule == "floor"
        and free_envelope.floor(q) == p
    ):
        return rule, None
    if rule.startswith("term") and rule[4:].isdigit():
        k = int(rule[4:])
        if q and k <= len(p) + 1 and expand(q, k) == p:
            return "term", k
    raise ValueError(f"invalid comparison {fmt(p)} --{rule}--> {fmt(q)}")


Route = tuple[tuple[Row, str], ...]


def wire(p: Row, path: Route, back: bool):
    h = validate(p)
    for q, rule in path:
        if q and validate(q) != h:
            raise ValueError("change of height")
        yield q, payload(q, p, rule) if back else payload(p, q, rule)
        p = q


def endpoints(p: Row, left: Route, right: Route):
    a = left[-1][0] if left else p
    c = right[-1][0] if right else p
    return free_envelope.floor(a), free_bounds.closure(c)


class Evidence(NamedTuple):
    p: Row
    left: Route
    right: Route

    def input(self):
        p, l, r = self
        return p, (list(wire(p, l, True)), list(wire(p, r, False)))

    def replay(self):
        self.input()
        a, c = endpoints(*self)
        lo = canonical(a)
        hi = canonical(c)
        if lo != hi:
            raise ValueError(f"bounds differ for {fmt(self.p)}")
        return lo

    def lines(self):
        p, l, r = self
        a, c = endpoints(p, l, r)
        yield f"lower {fmt(a)}"
        prev = p
        steps = []
        for q, k in l:
            steps.append(f"{fmt(q)} <= {fmt(prev)} ({k})")
            prev = q
        yield from reversed(steps)
        prev = p
        for q, k in r:
            yield f"{fmt(prev)} <= {fmt(q)} ({k})"
            prev = q
        yield f"upper {fmt(c)}"

    def record(self):
        return [fmt(self.p), *[[[fmt(q), k] for q, k in side] for side in self[1:]]]

    @classmethod
    def decode(cls, record):
        p, l, r = record
        return cls(parse(p), *(tuple((parse(q), k) for q, k in side) for side in (l, r)))


def checked(data):
    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    try:
        import build
    finally:
        sys.path.pop(0)
    out = build.run("NetworkProbe", "".join(json.dumps(d) + "\n" for d in data))
    for line in out:
        result = json.loads(line)
        yield None if result is None else tuple(map(tuple, result))


def verified(e: Evidence):
    (result,) = checked([e.input()])
    return result


class Found(NamedTuple):
    value: Row
    parent: tuple[Row, str] | None


def propagate(seeds, adjacent, *, maximize):
    """Visit once, in order of strongest starting value, then shortest path."""
    labels = {}
    by_rank = lambda item: item[1]
    for z, group in groupby(sorted(seeds, key=by_rank, reverse=maximize), key=by_rank):
        todo = deque()
        for p, v in group:
            if p not in labels:
                labels[p] = Found(z, None)
                todo.append(p)
        while todo:
            p = todo.popleft()
            for q, rule in adjacent.get(p, {}).items():
                if q not in labels:
                    labels[q] = Found(z, (p, rule))
                    todo.append(q)
    return labels


def follow(p: Row, labels):
    while labels[p].parent:
        p, rule = labels[p].parent
        yield p, rule


class Network:
    def __init__(self):
        self.forward = defaultdict(dict)
        self.reverse = defaultdict(dict)
        self.vertices = {}
        self.lo = {}
        self.hi = {}

    def link(self, p, q, rule):
        self.vertices[p] = self.vertices[q] = None
        if p != q and q not in self.forward[p]:
            self.forward[p][q] = self.reverse[q][p] = rule

    def build(self, rows, *, turns=False, op=options):
        for p in rows:
            self.vertices[p] = None
            for x, y, r in op(p, turns=turns):
                self.link(x, y, r)

    def bound(self, extra=None):
        lower = {}
        upper = {}
        for p in self.vertices:
            if extra and p in extra:
                lower[p] = upper[p] = extra[p]
            elif marked(p):
                lower[p] = upper[p] = canonical(p)
            else:
                lower[p] = canonical(free_envelope.floor(p))
                upper[p] = canonical(free_bounds.closure(p))
        self.lo = propagate(lower.items(), self.forward, maximize=True)
        self.hi = propagate(upper.items(), self.reverse, maximize=False)
        for p in self.vertices:
            if not lower[p] <= self.lo[p].value <= self.hi[p].value <= upper[p]:
                raise ValueError(("inconsistent bounds", p, self.lo[p], self.hi[p]))

    def evidence(self, p: Row):
        if self.lo[p].value == self.hi[p].value:
            return Evidence(p, tuple(follow(p, self.lo)), tuple(follow(p, self.hi)))


def neighbourhood(p: Row, depth=1, *, turns=False, limit=10000):
    validate(p)
    if depth < 0 or limit < 1:
        raise ValueError("use a nonnegative depth and a positive node limit")
    g = Network()
    g.vertices[p] = None
    todo = deque([(p, depth)])
    while todo and len(g.vertices) < limit:
        t, k = todo.popleft()
        if not k:
            continue
        size = prod(comb(len(c), sum(bool(x) for x in c)) for c in t)
        for x, y, r in options(t, complete=size <= limit, turns=turns, both=True):
            for z in (x, y):
                if z not in g.vertices:
                    todo.append((z, k - 1))
            g.link(x, y, r)
            if len(g.vertices) >= limit:
                break
    g.bound()
    return g


def atlas(h: int, n: int, *, turns=False):
    g = Network()
    g.build(tables(h, n), turns=turns)
    g.bound()
    return g


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--depth", type=int, default=1)
    cli.add_argument("--limit", type=int, default=10000)
    cli.add_argument("--turns", action="store_true")
    cli.add_argument("--all", action="store_true", help="enumerate all tables of this shape")
    cli.add_argument("--lean", action="store_true")
    args = cli.parse_args()
    p = parse(" ".join(args.columns))
    h = validate(p)
    if not h:
        cli.error("expected at least one column")
    if args.all:
        g = atlas(h, len(p), turns=args.turns)
    else:
        g = neighbourhood(p, args.depth, turns=args.turns, limit=args.limit)
    if e := g.evidence(p):
        for s in e.lines():
            print(s)
        y = e.replay()
        if args.lean:
            if verified(e) != y:
                raise RuntimeError("Lean comparison failed")
            print("Lean accepted")
        print(fmt(y))
    else:
        print("lower", fmt(g.lo[p].value))
        print("upper", fmt(g.hi[p].value))
        print("UNKNOWN")
