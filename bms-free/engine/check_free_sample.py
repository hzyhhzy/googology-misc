"""Deterministic samples of two-row unrestricted backward tables.

By default sample without replacement using independent uniform digits.
Use --max-high to limit only the second row. Gaps are explicitly recorded.
"""

from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter
from math import prod
from multiprocessing import Pool
from pathlib import Path
from random import Random

from free_bms import fmt, parse, marked, validate
from free_solver import normalize
from parents import standard
from marked_fast import solve


def draw(n, count, seed, max_high=None, positive=False):
    if n < 1 or count < 1 or max_high is not None and max_high < 0:
        raise ValueError("bad parameters")
    ranges = [
        (i - positive, min(i, max_high + 1) if max_high is not None else i) for i in range(2, n + 1)
    ]
    size = prod(w * h for w, h in ranges)
    rng = Random(seed)
    if count > size:
        raise ValueError("sample too large")
    indices = set()
    while len(indices) < count:
        a = rng.randrange(size)
        if a in indices:
            continue
        indices.add(a)
        v = []
        for f, g in reversed(ranges):
            a, y = divmod(a, g)
            a, x = divmod(a, f)
            v.append((x + positive, y))
        yield ((0, 0),) + tuple(reversed(v))


def run(item):
    p, budget, margin = item
    validate(p)
    r = normalize(p, budget=budget, margin=margin)
    if r:
        assert standard(r.answer)
    if marked(p):
        assert r and r.answer == solve(p).answer
    return p, r


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("--count", type=int, default=1000)
    cli.add_argument("--workers", type=int, default=2)
    cli.add_argument("--seed", type=int, default=7265143)
    cli.add_argument("--max-high", type=int)
    cli.add_argument("--positive", action="store_true")
    cli.add_argument("--budget", type=int, default=3)
    cli.add_argument("--margin", type=int)
    cli.add_argument("--out", type=Path)
    cli.add_argument("--input", type=Path)
    args = cli.parse_args()
    if args.input:
        sample = [
            parse(s.split("\t")[0])
            for s in args.input.read_text(encoding="utf8").splitlines()
            if s.strip()
        ]
        assert all(len(p) == args.n and validate(p) == 2 for p in sample)
    else:
        sample = list(draw(args.n, args.count, args.seed, args.max_high, args.positive))
    print(args, flush=True)
    d = Counter()
    misses = Counter()
    w = args.out.open("x", encoding="utf8", newline="\n") if args.out else None
    try:
        with Pool(args.workers, maxtasksperchild=140) as pool:
            for p, r in pool.imap(
                run, ((p, args.budget, args.margin) for p in sample), chunksize=8
            ):
                d["total"] += 1
                d["marked"] += int(marked(p))
                if r:
                    d["solved"] += 1
                else:
                    d["gap"] += 1
                    misses[len({g for _, g in p if g})] += 1
                    if d["gap"] <= 15:
                        print("unknown", fmt(p), flush=True)
                if w:
                    print(
                        fmt(p),
                        fmt(r.answer) if r else "",
                        "/".join(r.proof) if r else "",
                        sep="\t",
                        file=w,
                        flush=True,
                    )
                if d["total"] % 500 == 0:
                    print(d, misses, flush=True)
        print("OK", d, misses, flush=True)
    finally:
        if w:
            w.close()


if __name__ == "__main__":
    main()
