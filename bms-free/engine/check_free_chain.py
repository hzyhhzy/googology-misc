"""Generate or recheck the optional 3 x 4 path index, without stored answers."""

import json
from argparse import ArgumentParser
from collections import Counter
from itertools import chain
from multiprocessing import Pool

from free_bms import tables, marked
from free_chain import DEFAULT, INDEX, Network, Instructions, edges, direct, choose, bound, saved
from parents import standard
from marked_fast import solve


def solve_one(p):
    return p, direct(p, DEFAULT)


def compute(workers):
    seeds = {}
    counts = Counter()
    with Pool(workers) as pool:
        for i, (p, d) in enumerate(pool.imap(solve_one, tables(3, 4), chunksize=8), 1):
            if d:
                seeds[p] = d
                counts[d[1]] += 1
            if i % 1000 == 0:
                print(i, counts, flush=True)
    print("seeds", len(seeds), counts, flush=True)
    return seeds


def generate(seeds):
    g = Network()
    g.build(tables(3, 4), op=edges)
    print("vertices", len(g.vertices), "edges", sum(map(len, g.forward.values())), flush=True)
    bound(g, seeds)
    paths = {}
    ranks = set()
    for p in tables(3, 4):
        if e := choose(g, p, seeds):
            z = g.lo[p].value
            assert standard(z)
            if marked(p):
                assert z == solve(p).answer
            ranks.add(z)
            if p not in seeds or seeds[p][1] != DEFAULT[0]:
                paths[p] = e
                assert e.replay().answer == z
                assert e == Instructions.decode(json.loads(json.dumps(e.record())))
    print(
        "distinct",
        len(ranks),
        "total",
        len(paths) + sum(v[1] == DEFAULT[0] for v in seeds.values()),
        flush=True,
    )
    return paths


def write(data):
    tmp = INDEX.with_suffix(".jsonl.new")
    with tmp.open("w", encoding="utf8", newline="\n") as f:
        for p, t in sorted(data.items()):
            assert t.path.p == p
            print(json.dumps(t.record(), separators=(",", ":")), file=f)
    tmp.replace(INDEX)
    saved.cache_clear()


def check(data):
    counts = Counter()
    rules = Counter()
    for p, t in data.items():
        assert p == t.path.p and len(p) == 4 and len(p[0]) == 3
        assert t == Instructions.decode(json.loads(json.dumps(t.record())))
        v = t.replay()
        assert standard(v.answer)
        counts["paths"] += 1
        counts["longest"] = max(counts["longest"], len(t.path.left) + len(t.path.right))
        counts["no_edges"] += int(not t.path.left and not t.path.right)
        counts["marked_endpoints"] += int(t.low is None and t.high is None)
        rules.update(k for q, k in chain(t.path.left, t.path.right))
    print("OK", counts, rules, flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--build", action="store_true")
    cli.add_argument("--workers", type=int, default=3)
    args = cli.parse_args()
    if args.build:
        data = generate(compute(args.workers))
        if data:
            write(data)
            assert saved() == data
    elif not INDEX.is_file():
        cli.error("missing path file, use --build")
    check(saved())
