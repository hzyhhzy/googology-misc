"""Test the two marked endpoints and Lean's verified partial normalizer."""

from __future__ import annotations

from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

from free_bms import marked, tables
from free_bounds import ancestor, contained
from free_envelope import floor, ceiling, normalize
from free_guard import marked_lower
from free_solver import marked_nf

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def embeds(p, q, f):
    return all(ancestor(q, f[i], r, f[t]) for i, c in enumerate(p, 1) for r, t in enumerate(c) if t)


def small(h, n, stats):
    """Permit arbitrary skipped columns in either direction."""
    data = {p: (floor(p), ceiling(p)) for j in range(n + 1) for p in tables(h, j)}
    for p in data:
        for q in data:
            if len(p) > len(q) or not (marked(p) or marked(q)):
                continue
            for picks in combinations(range(1, len(q) + 1), len(p)):
                f = (0,) + picks
                if not embeds(p, q, f):
                    continue
                if marked(p):
                    assert embeds(p, data[q][0], f)
                    stats["lower-embeddings"] += 1
                if marked(q):
                    assert embeds(data[p][1], q, f)
                    stats["upper-embeddings"] += 1


def cases(full, stats):
    for h, n in [(2, 4), (3, 3), (4, 3)] + ([(2, 5), (3, 4)] if full else []):
        for i, p in enumerate(tables(h, n)):
            a, c = floor(p), ceiling(p)
            old = marked_lower(p)
            assert len(a) == len(p) == len(c)
            assert marked(a) and marked(c)
            assert contained(old, a) and contained(a, p) and contained(p, c)
            assert (p == a) == (p == c) == marked(p)
            assert floor(a) == ceiling(a) == a and floor(c) == ceiling(c) == c
            for j in range(1, len(p) + 1):
                for k in range(1, j):
                    seen = True
                    for r in range(h):
                        seen = seen and ancestor(p, j, r, k)
                        assert ancestor(a, j, r, k) == seen
            x, y = marked_nf(a), marked_nf(c)
            assert x <= y
            v = normalize(p)
            assert v == (x if x == y else None)
            stats["inputs"] += 1
            if a != old:
                stats["better-paths"] += 1
                assert marked_nf(old) <= x
                if marked_nf(old) < x:
                    stats["better-rank"] += 1
                    if v is not None:
                        stats["new"] += 1
            if p != a and v is not None:
                stats["nonmarked-equal"] += 1
            if n <= 3 or n == 4 and h == 2 or a != old or (a != p and v is not None) or i % 53 == 0:
                yield p, (a, c, v)


def check(batch):
    payload = "".join(json.dumps(p) + "\n" for p, _ in batch)
    for raw, (p, want) in zip(build.run("EnvelopeProbe", payload), batch, strict=True):
        a, cv = json.loads(raw)
        c, v = cv
        got = (
            tuple(map(tuple, a)),
            tuple(map(tuple, c)),
            None if v is None else tuple(map(tuple, v)),
        )
        if got != want:
            raise ValueError((p, want, got))


if __name__ == "__main__":
    stats = Counter()
    for h, n in [(2, 4), (3, 3), (4, 3)]:
        small(h, n, stats)
    batch = list(cases("--full" in sys.argv, stats))
    print("Checking", len(batch), stats, flush=True)
    check(batch)
    print("OK", stats)
