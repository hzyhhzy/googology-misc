"""Check concrete bounds with Lean, including deliberately damaged data."""

from __future__ import annotations

import sys
import json
from collections import Counter
from pathlib import Path

from check_free_demote import randoms
from check_free_frontier6 import cases as hard
from free_bms import tables
from free_demote import choices, certified, witness

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def inputs(full):
    yield from (p for p, _, _ in hard())
    for h, n in ([(2, 5), (3, 4), (4, 3), (5, 3)] if full else [(2, 4), (3, 3)]):
        yield from tables(h, n)
    yield from randoms(1200 if full else 50)


def lines(full, totals):
    for p in inputs(full):
        for q, flags in choices(p):
            w = witness(p, q)
            yield w, True
            totals["bounds"] += 1
            if not certified(p, flags):
                totals["adjusted"] += 1
            if totals["bounds"] % 7:
                continue
            _, (_, (s, c)) = w
            if c:
                yield (p, (q, (s, []))), False
                totals["bad-carry"] += 1
            if s:
                yield (p, (q, ([], c))), False
                totals["bad-safe"] += 1
            i = flags[0] - 1
            z = q[:i] + (q[i][:-2] + (0, 0),) + q[i + 1 :]
            yield (p, (z, (s, c))), False
            totals["bad-cell"] += 1


def check(batch):
    text = "".join(json.dumps(w) + "\n" for w, _ in batch)
    out = build.run("DemoteProbe", text)
    for result, (data, want) in zip(out, batch, strict=True):
        if json.loads(result) is not want:
            raise ValueError((data, want, result))


if __name__ == "__main__":
    stats = Counter()
    rows = []
    for row in lines("--full" in sys.argv, stats):
        rows.append(row)
        if len(rows) >= 7500:
            check(rows)
            print(stats, flush=True)
            rows = []
    if rows:
        check(rows)
    print("OK", stats)
