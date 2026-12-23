"""Compare the level-vector implementation against concrete ordinal DAGs."""

from argparse import ArgumentParser
from functools import lru_cache
from random import Random
from time import monotonic

from check import tables
from check_tower import sample_row
from proof_embedding import explosion
import normalize as n

o = n.notation
t = n.templates


@lru_cache(maxsize=8192)
def check_access(code):
    packed = t.CompactRank(t.from_plain(code))
    expected = o.encode(code)
    assert packed.width == len(expected)
    assert tuple(packed.columns()) == expected
    assert all(packed.column(i) == c for i, c in enumerate(expected, 1))
    assert n.compact_rank(expected) == packed
    assert packed.expression() == o.show(code)
    return packed


def check(inputs, detailed=False):
    start = monotonic()
    count = intermediate = 0
    prev = None
    for row in inputs:
        split = n.split_high_columns(row)
        plain = n.tower.Scanner(split, verify=True)
        packed = n.tower.Scanner(split, verify=True, algebra=t)
        code = plain.value()
        result = t.CompactRank(packed.value())
        assert check_access(code) == result, row
        if prev is not None:
            assert o.cmp(prev[0], code) == prev[1].compare(result), row
        prev = code, result
        if detailed:
            assert plain.sweeps.keys() == packed.sweeps.keys()
            for mask, p in plain.sweeps.items():
                q = packed.sweeps[mask]
                for u, v in ((p.steps, q.steps), (p.trials, q.trials),
                             *((w, q.words[i]) for i, w in p.words.items())):
                    assert u.keys() == v.keys(), row
                    for key, part in u.items():
                        vector = v[key]
                        assert t.from_plain(part) == vector, (row, mask, key)
                        assert o.width(part) == t.CompactRank(vector).width
                        if part and o.level(part) > 0:
                            k = o.level(part)
                            up = t.relocate(vector, k, k+2)
                            assert up == t.from_plain(o.relocate(part, k, k+2))
                            assert vector == t.relocate(up, k+2, k)
                        intermediate += 1
        count += 1
    print(count, "tables", intermediate, "intermediate sums",
          round(monotonic()-start, 2), "s", flush=True)


def large():
    for r in (1, 10, 20, 37):
        row = explosion(r)
        normal = n.compact_rank(row)
        width = 3*4**r-1
        assert normal.width == width
        direct = n.rank(row)
        for i in (1, 2, width//2, width-1, width):
            assert normal.column(i) == o.column(direct, i)
        assert normal.column(width) == (9*4**(r-1), 0)
    for i in (0, width+1, None, 0.5):
        try:
            normal.column(i)
        except IndexError:
            continue
        raise AssertionError(i)
    print("large random access passed", width, flush=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--min-size", type=int, default=0)
    p.add_argument("--max-size", type=int, default=6)
    p.add_argument("--samples", type=int, default=1000)
    p.add_argument("--seed", type=int, default=20261219)
    p.add_argument("--detailed", action="store_true")
    args = p.parse_args()
    for i in range(args.min_size, args.max_size+1):
        check(tables(i), args.detailed)
    rng = Random(args.seed)
    if args.samples:
        check((sample_row(rng, rng.randint(7, 16))
               for _ in range(args.samples)), True)
    large()
