"""Compare all projected pairs with the reference closure on full column records."""

from collections import Counter
from random import Random
import sys

from free_bms import tables
from free_guard import certify, protected
from free_guard_pairs import project, project_records


def inputs(full):
    for h, n in [(2, 4), (3, 3), (4, 3)] + ([(3, 4)] if full else []):
        yield from tables(h, n)
    rng = Random(795)
    for _ in range(600 if full else 20):
        h = rng.randrange(3, 6)
        n = rng.randrange(4, 8)
        yield tuple(tuple(rng.randrange(i) for _ in range(h)) for i in range(1, n + 1))


def check(full):
    d = Counter()
    for p in inputs(full):
        h = len(p[0])
        for r in range(1, h):
            for a in range(1, len(p)):
                y = project(p, r, a)
                g = certify(p, r, a)
                assert g.keep == y.keep == protected(p, r, a), (p, r, a)
                rows = project_records(h, r, g.records)
                assert rows == y.pairs, (p, r, a, y.pairs - rows, rows - y.pairs)
                d["passes"] += 1
                d["records"] += len(g.records)
                d["pairs"] += len(rows)
                d["protected"] += len(y.keep) - 1
        d["inputs"] += 1
    return d


if __name__ == "__main__":
    print("OK", check("--full" in sys.argv))
