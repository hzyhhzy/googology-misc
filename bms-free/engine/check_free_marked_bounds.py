"""Check the extremal marked comparison and call the certified bracket solver."""

from __future__ import annotations
from collections import Counter
from pathlib import Path
import json
import sys

from free_bms import tables, marked
from free_bounds import contained
from free_guard import covers, marked_lower, sandwich
from free_solver import marked_nf, normalize

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def cases(full, stats):
    for h, n in [(2, 4), (3, 3), (4, 3)] + ([(2, 5), (3, 4)] if full else []):
        all_marked = (
            tuple(p for p in tables(h, n) if marked(p)) if n <= 3 or (n == 4 and h == 2) else ()
        )
        for i, p in enumerate(tables(h, n)):
            stats["inputs"] += 1
            a = marked_lower(p)
            assert covers(a, p) and marked(a)
            assert (p == a) == marked(p)
            for q in all_marked:
                if covers(q, p):
                    assert contained(q, a), (p, a, q)
                    stats["maximal"] += 1
            if p == a:
                continue
            w = sandwich(p)
            _, (_, (c, (t, (s, e)))) = w
            assert marked(c) and contained(p, c)
            x, y = marked_nf(a), marked_nf(c)
            assert x <= y
            if x == y:
                if v := normalize(p, budget=0):
                    assert v.answer == x
                    stats["agrees"] += 1
                stats["solved"] += 1
                yield w, x
                if e:
                    yield (p, (a, (c, (t, (s, []))))), None
                    stats["missing"] += 1
                if i % 4 == 0:
                    yield (p, (a, (c, (t, ((0,) * len(s), e))))), None
                    stats["wrong-map"] += 1
            elif i % 41 == 0:
                yield w, None
                stats["distinct"] += 1


def check(batch):
    payload = "".join(json.dumps(w) + "\n" for w, _ in batch)
    for row, (w, want) in zip(build.run("BoundsProbe", payload), batch, strict=True):
        got = json.loads(row)
        if got is not None:
            got = tuple(map(tuple, got))
        if got != want:
            raise ValueError((w, want, got))


if __name__ == "__main__":
    stats = Counter()
    data = list(cases("--full" in sys.argv, stats))
    print("Checking", len(data), stats, flush=True)
    check(data)
    print("OK", stats)
