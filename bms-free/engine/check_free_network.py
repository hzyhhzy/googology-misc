"""Replay finite proofs from a graph and optionally verify every proof in Lean."""

from collections import Counter
from itertools import chain
import json
from pathlib import Path

from free_bms import tables, parse, marked, fmt
from free_network import Network, Evidence, checked, canonical, endpoints


def check(h, n, *, lean=False, turns=False, write=None):
    from free_network import atlas

    g = atlas(h, n, turns=turns)
    stats = Counter()
    steps = Counter()
    todo = []
    lines = []

    def flush():
        if not todo:
            return
        if lean:
            out = checked([d for d, z, p in todo])
            for v, (d, z, p) in zip(out, todo, strict=True):
                assert v == z, (d, z, v)
                stats["lean"] += 1
        todo.clear()

    def test(e):
        p = e.p
        a = e.replay()
        assert a == g.lo[p].value == g.hi[p].value
        assert e == Evidence.decode(e.record())
        assert not marked(p) or a == canonical(p)
        length = len(e.left) + len(e.right)
        stats["max_edges"] = max(stats["max_edges"], length)
        stats["solved"] += 1
        steps.update(k for q, k in chain(e.left, e.right))
        if write and length:
            lines.append(json.dumps(e.record(), separators=(",", ":")))
        if lean:
            todo.append((e.input(), a, p))
            if len(todo) == 1500:
                flush()
                print(h, n, stats, flush=True)

    for p in tables(h, n):
        stats["tables"] += 1
        if marked(p):
            stats["marked"] += 1
        a, b = endpoints(p, (), ())
        if canonical(a) == canonical(b):
            stats["envelope"] += 1
        if e := g.evidence(p):
            test(e)
    flush()
    if write:
        Path(write).write_text("\n".join(lines) + "\n", encoding="utf8")
    print("OK", h, n, len(g.vertices), sum(map(len, g.forward.values())), stats, steps, flush=True)


def bad():
    from free_network import neighbourhood

    p = parse("000 111 020 211")
    e = neighbourhood(p).evidence(p)
    assert e and e.right and e.right[0][1] == "inject"
    v = e.input()
    false = e.input()
    false[1][1][0][1][1][1].clear()
    assert list(checked([v, false, (p, ([], []))])) == [e.replay(), None, None]
    print("OK control, missing evidence, unequal bounds", flush=True)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("height", type=int, nargs="?", default=3)
    cli.add_argument("width", type=int, nargs="?", default=3)
    cli.add_argument("--lean", action="store_true")
    cli.add_argument("--turns", action="store_true")
    cli.add_argument("--write")
    args = cli.parse_args()
    check(args.height, args.width, lean=args.lean, turns=args.turns, write=args.write)
    if args.lean:
        bad()
