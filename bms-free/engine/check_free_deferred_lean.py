"""Test Lean's decision procedure on skipped columns, altered maps, and exact ranks."""

from __future__ import annotations
import json
import sys
from collections import Counter
from pathlib import Path
from random import Random
from free_bms import parse, tables, marked
from free_bounds import closure
from free_deferred import witness
from free_envelope import normalize as sandwich
from free_solver import marked_nf
from check_free_deferred import sample
from free_splice import clear

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def cases(full, compare_long=False):
    for line in (
        "00 10 01 22 33 55",
        "00 10 01 33 22 44",
        "00 10 01 22 33 02",
        "00 10 02 21 33 02",
    ):
        p = parse(line)
        if line.endswith("02"):
            p = clear(p, 5)
        s = closure(p)
        assert witness(s, p) is not None
        if compare_long and len(p) > 6:
            # The marked normalizer can construct very long intermediate
            # tables here. Still check the full delayed map in Lean.
            t = tuple(range(len(s) + 1))
            yield (s, (p, (t, False))), True, "long-maps"
        else:
            yield p, marked_nf(s), "examples"
    for h, n in [(2, 4), (3, 3)] + ([(2, 5), (3, 4), (2, 6)] if full else []):
        for ix, p in enumerate(tables(h, n)):
            if n > 4 and marked(p):
                continue
            s = closure(p)
            ok = witness(s, p) is not None
            if n < 4 or h == 2 and n == 4 or ok or ix % 89 == 0 and n < 6:
                yield p, marked_nf(s) if ok else sandwich(p), "equal" if ok else "other"
            if n < 5 and ix % 23 == 0:
                t = tuple(range(len(s) + 1))
                yield (s, (p, (t, True))), (ok, marked_nf(s) if ok else None), "both"
    rng = Random(830)
    for j in range(2400 if full else 100):
        s, p, f = sample(rng)
        assert witness(s, p, f) is not None
        yield (s, (p, (f, False))), True, "maps"
        bad = (0, 0) + f[2:]
        yield (s, (p, (bad, False))), False, "broken"
        i = rng.randrange(1, len(s))
        k = f[i]
        q = p[: k - 1] + ((0,) * len(s[0]),) + p[k:]
        yes = witness(s, q, f) is not None
        yield (s, (q, (f, False))), yes, "still-valid" if yes else "broken-edge"


def check(batch, stats):
    data = "".join(json.dumps(t) + "\n" for t, _, _ in batch)
    for output, (args, want, label) in zip(build.run("DeferredProbe", data), batch, strict=True):
        assert json.loads(output) == json.loads(json.dumps(want)), (args, want, output)
        stats[label] += 1
    print(stats, flush=True)


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--compare-long", action="store_true",
                     help="test only comparison on the two 17-column examples")
    args = cli.parse_args()
    batch = []
    stats = Counter()
    for item in cases(args.full, args.compare_long):
        batch.append(item)
        if len(batch) >= 2900:
            check(batch, stats)
            batch = []
    if batch:
        check(batch, stats)
    print("OK", stats)
