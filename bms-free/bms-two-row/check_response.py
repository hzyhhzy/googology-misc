"""Check the optimal width bound against actual, unsimplified expansions."""

from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from random import Random
from time import monotonic

from check import heights, tables
from check_tower import sample_row
import normalize as n

o = n.notation


def standard_layers(size):
    """Every standard forest extends a standard prefix at its right edge."""
    layer = [()]
    yield [((), ())]
    for _ in range(size):
        new = []
        for r in layer:
            p = len(r)
            while True:
                q = p
                while True:
                    row = r + ((p, q),)
                    if o.read_standard(row) is not None:
                        new.append(row)
                    if not q:
                        break
                    q = r[q-1][0]
                if not p:
                    break
                p = r[p-1][0]
        layer = new
        yield sorted((heights(r), r) for r in layer)


def cross_cut(row):
    ends = {}
    for i, (_, q) in enumerate(row, 1):
        if q:
            ends[q] = i
    return max((sum(q < i <= end for q, end in ends.items())
                for i in range(1, len(row)+1)), default=0)


def compare_to_largest(row, layers, counts):
    # Each of the smaller targets of the same length costs the same index.
    # It suffices to check the largest one below this input.
    standard = n.normalize(row)
    cap = heights(standard)
    if not row:
        return
    crossing = cross_cut(row)
    for h, layer in enumerate(layers):
        j = bisect_left(layer, (cap,))
        if not j:
            continue
        k = max(0, h-1)
        goal = layer[j-1][1]
        down = n.expand(row, k)
        assert cross_cut(down) <= 2*crossing
        achieved = n.rank(down)
        v = o.read_standard(goal)
        assert o.cmp(achieved, v) >= 0, (row, k, goal, o.encode(achieved))
        counts["expansions"] += 1
        counts["covered pairs"] += j
        counts["equal"] += achieved == v


def simulate(source, target, steps):
    counts = Counter()
    for k in steps:
        if not source:
            break
        assert n.compare_rank(source, target) <= 0
        child = n.expand(source, k)
        index = n.least_response(target, child)
        assert index is not None and index <= n.response_bound(child)
        reply = n.expand(target, index)
        assert n.compare_rank(child, reply) <= 0
        if index:
            assert n.compare_rank(child, n.expand(target, index-1)) > 0
        counts["positive"] += index > 0
        counts["steps"] += 1
        source, target = child, reply
    return counts


def examples():
    omega = ((0, 0), (1, 0))
    for i in range(30):
        target = ((0, 0),)*i
        assert n.least_response(omega, target) == n.response_bound(target) == max(0, i-1)
    assert n.least_response((), ()) is None
    assert n.least_response(omega, omega) is None
    assert n.least_response(((0, 0),), omega) is None
    r = ((0, 0), (0, 0), (1, 1), (2, 2))
    s = n.normalize(r)
    assert n.least_response(r, n.expand(s, 0)) == 1
    assert n.response_bound(n.expand(s, 0)) == 2
    raw = ((0, 0), (1, 0), (2, 2), (2, 1), (2, 2))
    assert n.response_bound(raw) == 2
    for p in (r, raw):
        s = n.normalize(p)
        for u, v in ((s, p), (p, s)):
            assert simulate(u, v, (2, 0, 1, 0, 1))["steps"] > 0
    print("Optimal family, low and high replies passed.", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--min-size", type=int, default=1)
    parser.add_argument("--max-size", type=int, default=5)
    parser.add_argument("--target", type=int, default=6)
    parser.add_argument("--samples", type=int, default=300)
    parser.add_argument("--seed", type=int, default=20261219)
    args = parser.parse_args()
    examples()
    layers = list(standard_layers(args.target))
    print("targets", [len(x) for x in layers], flush=True)
    for k in range(args.min_size, args.max_size+1):
        start = monotonic()
        counts = Counter()
        for r in tables(k):
            compare_to_largest(r, layers, counts)
        print("width", k, dict(counts), round(monotonic()-start, 2), "s", flush=True)
    counts = Counter()
    rng = Random(args.seed)
    for _ in range(args.samples):
        r = sample_row(rng, rng.randint(3, 10))
        compare_to_largest(r, layers, counts)
        s = n.normalize(r)
        for a, b in ((r, s), (s, r)):
            counts.update(simulate(a, b, (rng.randrange(3), rng.randrange(2), 0)))
    if args.samples:
        print("samples", args.samples, dict(counts), flush=True)
