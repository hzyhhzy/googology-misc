"""Finite comparison paths with extra rules and independent endpoint solvers.

The saved instructions do not contain any ranks. Theorems with paper proofs
are allowed here. Use free_network.py --lean for the smaller certified core.
"""

from __future__ import annotations

from collections import deque
from functools import lru_cache
import json
from pathlib import Path
from typing import NamedTuple

from free_bms import Row, control, fmt, parse, restart, tables, validate
from free_network import Network, Evidence, options, payload, endpoints, canonical
import free_bounds, free_bridge, free_cap, free_envelope, free_fill
import free_frag, free_silent, free_surround, free_private, free_rotate, free_box


def equivalent(p: Row, *, turns=False):
    yield "frag", free_frag.compress(p)
    yield "shadow", free_cap.shadows(p)
    for w in free_fill.choices(p):
        yield "fill", w.apply(p)
    if len(p[0]) == 2:
        yield "bridge", free_bridge.bridge(p)
        yield "surround", free_surround.fill(p)
        yield "detour", free_silent.reduce(p)
        for i in free_fill.redundant(p):
            yield "redundant", free_fill.lower(p, i)
    for a, b in free_box.ranges(p):
        yield "box", free_box.Box(p, a, b).result()
    if turns:
        for q, _ in free_rotate.private(p, lower=False):
            yield "rotate", q
        for q, _ in free_private.options(p):
            yield "private", q
        if control(p[-1]):
            yield "restart", restart(p)


def edges(p: Row, *, turns=False, both=False, complete=True):
    if not p:
        return
    yield from options(p, turns=turns, both=both, complete=complete)
    for name, q in equivalent(p, turns=turns):
        if not q or q == p or len(q[0]) != len(p[0]) or (not turns and len(q) != len(p)):
            continue
        yield p, q, "=" + name
        yield q, p, "~" + name
    if b := free_bridge.interval(p):
        yield b[0], p, "bridge-low"
        yield p, b[1], "bridge-high"
    yield free_envelope.floor(p), p, "floor"
    yield p, free_bounds.closure(p), "ceil"


def verify_edge(p: Row, q: Row, rule: str):
    if rule.startswith(("=", "~")):
        a, b = (p, q) if rule[0] == "=" else (q, p)
        if not a or (rule[1:], b) not in equivalent(a, turns=True):
            raise ValueError("invalid equivalence")
    elif rule in ("bridge-low", "bridge-high"):
        low = rule == "bridge-low"
        b = free_bridge.interval(q if low else p)
        if b is None or b[0 if low else 1] != (p if low else q):
            raise ValueError("invalid bridge")
    else:
        payload(p, q, rule)


def direct(p: Row, schedule):
    """First successful endpoint computation. Every retry specifies its margin."""
    from free_solver import normalize

    for b, m in schedule:
        if (v := normalize(p, budget=b, margin=m)) is not None:
            return v.answer, (b, m)
    return None


DEFAULT = ((3, 0), (1, 2))
Mode = tuple[int, int] | None


class Instructions(NamedTuple):
    path: Evidence
    low: Mode
    high: Mode

    def record(self):
        return [*self.path.record(), self.low, self.high]

    @classmethod
    def decode(cls, data):
        p, l, r, lo, hi = data
        return cls(Evidence.decode((p, l, r)), *(None if x is None else tuple(x) for x in (lo, hi)))

    def replay(self):
        from free_solver import normalize, Result

        p, l, r = self.path
        h = validate(p)
        a, c = endpoints(p, l, r)
        steps = ["chain"]
        bounds = []
        cache = {}
        for down, path, mode, end in ((True, l, self.low, a), (False, r, self.high, c)):
            prev = p
            steps.append("lower" if down else "upper")
            for q, rule in path:
                if q and validate(q) != h:
                    raise ValueError("invalid path height")
                verify_edge(q, prev, rule) if down else verify_edge(prev, q, rule)
                steps.append(f"{rule}[{fmt(q)}]")
                prev = q
            if mode is None:
                steps.append("marked-floor" if down else "marked-ceiling")
                bounds.append(canonical(end))
            else:
                b, m = mode
                if (prev, mode) not in cache:
                    cache[prev, mode] = normalize(prev, budget=b, margin=m)
                v = cache[prev, mode]
                if v is None:
                    raise ValueError("endpoint no longer solved")
                steps.append(f"direct({b},{m})")
                steps.extend(v.proof)
                bounds.append(v.answer)
        if bounds[0] != bounds[1]:
            raise ValueError(f"different endpoints for {fmt(p)}")
        return Result(bounds[0], tuple(steps))


def choose(g: Network, p: Row, sources):
    """Use a marked bound in preference to a paper computation at equal rank."""
    if e := g.evidence(p):
        a, c = endpoints(*e)

        def mode(route, end):
            if canonical(end) == g.lo[p].value:
                return None
            q = route[-1][0] if route else p
            return sources[q][1]

        return Instructions(e, mode(e.left, a), mode(e.right, c))


def bound(g: Network, sources):
    g.bound({p: d[0] for p, d in sources.items()})


def search(p: Row, *, depth=1, limit=2000, all_tables=False, turns=False, schedule=DEFAULT):
    """Compute two comparison chains online, with no saved paths."""
    h = validate(p)
    if not h or depth < 0 or limit < 1:
        raise ValueError("nonempty input, nonnegative depth, positive node limit expected")
    g = Network()
    if all_tables:
        g.build(tables(h, len(p)), turns=turns, op=edges)
    else:
        from math import comb, prod

        g.vertices[p] = None
        todo = deque([(p, depth)])
        while todo and len(g.vertices) < limit:
            a, d = todo.popleft()
            if not d:
                continue
            size = prod(comb(h, sum(bool(x) for x in c)) for c in a)
            for x, y, k in edges(a, turns=turns, both=True, complete=size <= limit):
                for q in (x, y):
                    if q not in g.vertices:
                        todo.append((q, d - 1))
                g.link(x, y, k)
                if len(g.vertices) >= limit:
                    break
    sources = {}
    g.bound()
    if choose(g, p, sources) is None:
        for q in g.vertices:
            if q and not g.evidence(q) and (v := direct(q, schedule)):
                sources[q] = v
        bound(g, sources)
    return choose(g, p, sources), g.lo[p].value, g.hi[p].value


INDEX = Path(__file__).with_name("free-3x4-paths.jsonl")


@lru_cache(1)
def saved():
    data = {}
    if INDEX.exists():
        for line in INDEX.read_text(encoding="utf8").splitlines():
            if not line:
                continue
            t = Instructions.decode(json.loads(line))
            if t.path.p in data:
                raise ValueError("duplicate source")
            if any(m is not None and m not in DEFAULT for m in (t.low, t.high)):
                raise ValueError("invalid search parameters")
            data[t.path.p] = t
    return data


def replay(p: Row):
    if t := saved().get(p):
        return t.replay()


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--all", action="store_true")
    cli.add_argument("--saved", action="store_true")
    cli.add_argument("--turns", action="store_true")
    cli.add_argument("--depth", type=int, default=1)
    cli.add_argument("--limit", type=int, default=2000)
    args = cli.parse_args()
    p = parse(" ".join(args.columns))
    if args.saved:
        t = saved().get(p)
    else:
        t, a, b = search(
            p, depth=args.depth, limit=args.limit, turns=args.turns, all_tables=args.all
        )
        if not t:
            print("lower", fmt(a))
            print("upper", fmt(b))
    if t:
        v = t.replay()
        print(fmt(v.answer))
        print(" -> ".join(v.proof))
    else:
        print("UNKNOWN")
