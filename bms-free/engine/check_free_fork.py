"""Cross-check the common-path cap at every seam and by actual path enumeration."""

from __future__ import annotations

from collections import Counter
from random import Random
import sys

from free_bms import control, expand, parse, tables, turn
from free_fork import heights, longest, term


def check(p, stats):
    d = heights(p)
    if d is None:
        stats["outside"] += 1
        return
    stats["certificates"] += 1
    stats["positive"] += max(d) > 0
    assert len(longest(p)) <= max(d) + 1
    m = control(p[-1])
    if m:
        u = p[-1][m - 1]
        q = turn(p)
        got = heights(q)
        # The pointwise least depth at the seam is inherited from the
        # controller in a third-row cut, from the base for the other rows.
        expected = d[:-1] + (d[-1] if m == 3 else d[u],) + d[u + 1 :]
        assert got == expected, (p, d, q, got, expected)
        stats["turn"] += 1
    for k in range(4):
        q = expand(p, k)
        b = heights(q)
        assert b is not None and max(b) <= max(d)
        assert len(longest(q)) <= max(b) + 1
        stats["terms"] += 1


def random_table(rng, n):
    H = [0]
    p = []
    roots = []
    for i in range(1, n + 1):
        h = rng.choice(roots) if roots and rng.random() < 0.63 else 0
        g = rng.choice([j for j in range(i) if not h or not j or H[j] == h])
        f = rng.choice([0] + [j for j in range(1, i) if H[j] < j and H[j] >= max(H[g], h)])
        p.append((f, g, h))
        if not h:
            roots.append(i)
        H.append(h or i)
    return tuple(p)


def main(full):
    stats = Counter()
    for n in range(1, 6 if full else 5):
        for p in tables(3, n):
            check(p, stats)
    for k in range(161):
        p = term(k)
        assert heights(p) == (0, 0) + tuple(range(k + 1))
        assert len(longest(p)) == k + 1
        stats["sharp"] += 1
    rng = Random(5337)
    for _ in range(5000 if full else 300):
        p = random_table(rng, rng.randrange(4, 14))
        cap = max(heights(p))
        for _ in range(9):
            if not p:
                break
            check(p, stats)
            p = expand(p, rng.randrange(4), limit=44)
            assert max(heights(p)) <= cap
            stats["moves"] += 1
    # The middle row alone can run across arbitrarily many bases.
    for k in range(1, 32):
        p = expand(parse("000 011 221 331"), k)
        assert p[1:] == tuple(
            (i if i % 3 != 1 else 0, i, i - (i - 1) % 3 if i % 3 else 0) for i in range(1, len(p))
        )
        assert max(heights(p)) == 2
        assert len(longest(p)) == 3
    print("OK", stats)


if __name__ == "__main__":
    main("--full" in sys.argv)
