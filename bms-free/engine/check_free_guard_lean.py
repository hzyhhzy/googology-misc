"""Recheck unrestricted, variable-height parent-chain comparisons in Lean."""

from __future__ import annotations
import json
from collections import Counter
from pathlib import Path
from random import Random
import sys

from free_bms import tables
from free_bounds import shorten, shorten_top
from free_guard import shorten_inner, witness, protected

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def pairs(full):
    sizes = [(3, 3), (4, 3)]
    if full:
        sizes += [(2, 4), (3, 4)]
    for h, n in sizes:
        for j, q in enumerate(tables(h, n)):
            for p, _, _ in shorten_inner(q):
                yield p, q, None
            if j % 19 == 0:
                for fn in (shorten, shorten_top):
                    for p, _, _ in fn(q):
                        yield p, q, None
    rng = Random(612)
    for _ in range(500 if full else 30):
        h = rng.randrange(2, 6)
        n = rng.randrange(3, 7)
        q = tuple(
            tuple(rng.randrange(1, i) if i > 1 else 0 for _ in range(h)) for i in range(1, n + 1)
        )
        # Keep a subsequence of columns and shorten several rows at once.
        t = (0, 1) + tuple(i for i in range(2, n) if rng.random() < 0.68) + (n,)
        p = tuple(
            tuple(
                rng.choice([j for j in range(1, i) if x in protected(q, r, t[j])] or [0])
                for r, x in enumerate(q[v - 1], 1)
            )
            for i, v in enumerate(t[1:], 1)
        )
        yield p, q, t


def cases(full, stats, paired=False):
    for p, q, t in pairs(full):
        w = witness(p, q, t, paired=paired)
        assert w is not None, (p, q, t)
        yield w, True
        _, (_, (u, books)) = w
        stats["accepted"] += 1
        if len(books) > 1:
            stats["multiple"] += 1
        if len(p) < len(q):
            stats["subsequence"] += 1
        if stats["accepted"] % 5 == 0:
            yield (p, (q, ((1,) + u[1:], books))), False
            stats["bad-addr"] += 1
            if books:
                yield (p, (q, (u, []))), False
                yield (p, (q, (u, [(entries, []) for entries, _ in books]))), False
                yield (p, (q, (u, [([], k) for _, k in books]))), False
                stats["bad-certs"] += 3
        if len(books) == 1 and stats["accepted"] % 23 == 0:
            # Remove every erased (even-tagged) copy with an active counterpart.
            entries, k = books[0]
            if paired:
                missing = [(i, c) for i, c in entries if c[1][1] % 2]
            else:
                missing = [(i, c) for i, c in entries if i % 2]
            yield (p, (q, (u, [(missing, k)]))), False
            stats["bad-mask"] += 1


def check(batch, paired=False):
    payload = "".join(json.dumps(w) + "\n" for w, _ in batch)
    out = build.run("GuardPairsProbe" if paired else "GuardProbe", payload)
    for result, (w, want) in zip(out, batch, strict=True):
        if json.loads(result) is not want:
            raise ValueError((w, want, result))


if __name__ == "__main__":
    stats = Counter()
    batch = []
    use_pairs = "--records" not in sys.argv
    for w in cases("--full" in sys.argv, stats, use_pairs):
        batch.append(w)
        if len(batch) >= 2200:
            check(batch, use_pairs)
            print(stats, flush=True)
            batch = []
    if batch:
        check(batch, use_pairs)
    print("OK", stats)
