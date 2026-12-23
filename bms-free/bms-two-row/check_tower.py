"""Cross-check the unrestricted two-row scanner. Run with python -B."""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path
from random import Random
from time import monotonic

import normalize as n
import tower_raw
from check import tables, heights, parents, numeric_expand, reachable

ordinals = n.notation
scan = n.tower.evaluate


@lru_cache(maxsize=32768)
def verify_standard(row):
    value = ordinals.read_standard(row)
    assert value is not None, row
    matrix = heights(row)
    assert parents(matrix) == row and reachable(matrix), row
    assert scan(n.split_high_columns(row), verify=True) == value, row
    assert ordinals.width(value) == len(row)
    assert all(ordinals.column(value, i) == c for i, c in enumerate(row, 1))
    for k in range(3 if row and row[-1][0] else 1):
        child = n.expand(row, k)
        assert heights(child) == numeric_expand(matrix, k), (row, k)
        assert ordinals.read_standard(child) is not None, (row, k, child)
    return value


def check_children(row, value, count=3):
    if not row:
        return
    prev = None
    for k in range(count if row[-1][0] else 1):
        sub = n.expand(row, k)
        v = n.rank(sub, verify=True)
        assert ordinals.cmp(v, value) < 0, (row, sub, k, v, value)
        if prev is not None:
            assert ordinals.cmp(prev, v) < 0, (row, k, prev, v)
        if not row[-1][0]:
            assert ordinals.add(v, ordinals.ONE) == value
        prev = v


def exhaustive(size, legacy=False, descend=False, all_masks=False, raw=False):
    start = monotonic()
    totals = Counter()
    values = {}
    widest = ()
    for row in tables(size):
        split = n.split_high_columns(row)
        value = scan(split, verify=True)
        canonical = ordinals.encode(value)
        assert len(canonical) < 1 << size
        if raw:
            other = tower_raw.RawScanner(row)
            assert other.value() == value, row
            totals.update(other.counts)
        if all_masks:
            assert scan(split, verify=True, reduce=False) == value, row
        if canonical not in values:
            values[canonical] = verify_standard(canonical)
        assert values[canonical] == value, (row, canonical, value)
        assert (row == canonical) == (ordinals.read_standard(row) is not None), row
        assert (row == canonical) == n.is_reachable(row), row
        totals["tables"] += 1
        totals["standard"] += row == canonical
        if len(canonical) > len(widest):
            widest = canonical
            witness = row
        if legacy:
            old = n.normalize_legacy(row)
            if isinstance(old, n.AtLeastSquare):
                totals["new"] += 1
            else:
                assert old.pointers == canonical, (row, old, canonical)
                totals["old"] += 1
        if descend:
            check_children(row, value)
            totals["child checks"] += (3 if row[-1][0] else 1) if row else 0
    prev = None
    for canonical in sorted(values, key=heights):
        v = values[canonical]
        if prev is not None:
            assert ordinals.cmp(prev, v) < 0, (prev, v)
        prev = v
    totals["outputs"] = len(values)
    totals["max width"] = len(widest)
    print(size, dict(totals), round(monotonic()-start, 2), "s", flush=True)
    if widest:
        print("  example", witness, "->", widest, flush=True)
    return totals


def sample_row(rng, width):
    row = []
    chain = rng.random()
    high = rng.random()
    for i in range(width):
        p = i if rng.random() < chain else rng.randrange(i+1)
        route = []
        q = p
        while q:
            route.append(q)
            q = row[q-1][0]
        q = rng.choice(route) if p and rng.random() < high else 0
        row.append((p, q))
    return tuple(row)


def samples(count, raw=False, seed=20261219):
    rng = Random(seed)
    totals = Counter()
    for i in range(count):
        row = sample_row(rng, rng.randint(7, 14))
        split = n.split_high_columns(row)
        v = scan(split, verify=True)
        out = ordinals.encode(v)
        if raw:
            other = tower_raw.RawScanner(row)
            assert other.value() == v, row
            totals.update(other.counts)
        assert ordinals.read_standard(out) == v, (row, out)
        assert scan(n.split_high_columns(out), verify=True) == v, row
        assert reachable(heights(out)) and parents(heights(out)) == out
        if i % 10 == 0:
            assert scan(split, verify=True, reduce=False) == v, row
        # A still independent reference for all cases through phi_omega(0).
        partial = n.normalize_through_phi_omega(row)
        if partial is not None:
            assert out == partial, row
            totals["finite grades"] += 1
        if i % 3 == 0:
            check_children(row, v, 3)
            totals["descents"] += 1
        # Private high leaves need not be adjacent to their low parent.
        if split and split[-1][0] and i % 5 == 0:
            child = n.expand(split, 1)
            assert scan(child, verify=True) == n.rank(child, verify=True), (row, child)
            totals["nonadjacent"] += 1
        totals["tables"] += 1
    print("samples", dict(totals), flush=True)


def cases():
    def row(s):
        return tuple(n._pair(c) for c in s.split())

    examples = (
        ("00 10 22 31", "00 11 21"),
        ("00 10 22 21 22", "00 11 22"),
        ("00 00 11 22 33", "00 11 22 31 44"),
        ("00 00 11 22 33 44", "00 11 22 33 42 55"),
        ("00 10 22 31 30", "00 11 22 31 30"),
        ("00 00 00 11 33 40 33 53 66 94", "00 11 22 33 43"),
    )
    for src, dst in examples:
        a, b = row(src), row(dst)
        assert n.normalize(a, verify=True) == b
        assert tower_raw.evaluate(a) == n.rank(a)
        assert n.normalize_known(a).pointers == b
        assert n.compare_rank(a, b) == 0
        assert n.standard_width(a) == len(b)
        assert n.standard_column(a, len(b)) == b[-1]
        check_children(a, n.rank(a), 4)
    raw, standard = map(row, Path(__file__).with_name("width-20-to-317.txt")
                        .read_text(encoding="utf-8").splitlines())
    assert n.normalize(raw, verify=True) == standard
    assert tower_raw.evaluate(raw) == n.rank(raw)
    assert n.standard_width(raw) == 317
    assert n.standard_column(raw, 317) == standard[-1]
    for k in (0, 318):
        try:
            n.standard_column(raw, k)
        except IndexError:
            continue
        raise AssertionError(k)
    for bad in ("10", "00 11 00 32", "00 10 23", "00 00 12"):
        try:
            n.normalize(row(bad))
        except ValueError:
            continue
        raise AssertionError(bad)
    for d in range(1, 9):
        base = (tuple((i, 0) for i in range(d))
                + tuple((d, j) for j in range(1, d+1)))
        tail = ((d+1, 0),)
        diag = tuple((i, i) for i in range(d+1))
        assert n.normalize(base, verify=True) == diag
        engine = n.tower.Scanner(n.split_high_columns(base+tail), verify=True)
        value = engine.value()
        assert len(engine.sweeps) == 2**d
        assert ordinals.encode(value) == diag+tail
        assert tower_raw.evaluate(base+tail) == value
    print("specific cases, large width, all subsets and invalid edges passed", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--min-size", type=int, default=0)
    parser.add_argument("--max-size", type=int, default=6)
    parser.add_argument("--legacy", action="store_true")
    parser.add_argument("--descend", action="store_true")
    parser.add_argument("--all-masks", action="store_true")
    parser.add_argument("--raw", action="store_true",
                        help="also run the unsplit scanner and check the width proof")
    parser.add_argument("--samples", type=int, default=0)
    parser.add_argument("--seed", type=int, default=20261219)
    options = parser.parse_args()
    cases()
    for width in range(options.min_size, options.max_size+1):
        exhaustive(width, options.legacy, options.descend, options.all_masks, options.raw)
    if options.samples:
        samples(options.samples, options.raw, options.seed)
