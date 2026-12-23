"""Recompute the first two nonzero terms of the two-row six-column census.

Only apply the more expensive search to terms for which every smaller
budget failed. Keep the unresolved inputs and their earlier bounds for
subsequent passes. The index itself is never changed.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from multiprocessing import Pool
import json
from check_free_expansion6 import DATA, DIR, look, pos, prepare, values
from free_bms import control, expand, fmt, parse, tables


def verify(task):
    directory, i, prefix, budget, after = task
    path = directory / f"{i:03d}.json"
    known = Counter()
    gaps = []
    if after:
        old = json.loads((after / path.name).read_bytes())
        assert old["budget"] < budget
        known.update(old["known"])
        rows = (
            (parse(p), k, parse(lo) if lo else None, parse(hi) if hi else None)
            for p, k, lo, hi in old["gaps"]
        )
        first = old["budget"] + 1
    else:
        rows = ((p, 0, None, None) for p in tables(2, 6, prefix) if control(p[-1]))
        first = 0
    for p, _, one, two in rows:
        n = values[pos(p)]
        t0 = look(p[:-1], 15, 0)
        result = [t0, one, two, n]
        for k in (1, 2):
            if result[k] is not None:
                continue
            q = expand(p, k)
            for b in range(first, budget + 1):
                z = look(q, 15, b)
                if z is not None:
                    result[k] = z
                    known[f"{k}@{b}"] += 1
                    break
        r = [a for a in result if a is not None]
        assert all(x < y for x, y in zip(r, r[1:])), (p, result)
        if None in result:
            gaps.append(
                (
                    fmt(p),
                    [k for k in (1, 2) if result[k] is None],
                    fmt(result[1]) if result[1] else "",
                    fmt(result[2]) if result[2] else "",
                )
            )
    missing = sum(len(row[1]) for row in gaps)
    assert sum(known.values()) + missing == 1750
    data = {"known": known, "missing": missing, "budget": budget, "gaps": gaps}
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, sort_keys=True, separators=(",", ":")), encoding="ascii")
    tmp.replace(path)
    return known, missing


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--budget", type=int, default=1)
    cli.add_argument("--workers", type=int, default=3)
    cli.add_argument("--after", type=int)
    cli.add_argument("--resume", action="store_true")
    args = cli.parse_args()
    stamp = sha256(DATA.read_bytes()).hexdigest()[:12]

    def folder(b):
        return DIR / f".terms6-{stamp}-{b}"

    directory = folder(args.budget)
    directory.mkdir(exist_ok=True)
    after = folder(args.after) if args.after is not None else None
    tasks = []
    d = Counter()
    gaps = 0
    for i, p in enumerate(tables(2, 4)):
        path = directory / f"{i:03d}.json"
        if args.resume and path.exists():
            old = json.loads(path.read_bytes())
            assert old["budget"] == args.budget
            d.update(old["known"])
            gaps += old["missing"]
        else:
            tasks.append((directory, i, p, args.budget, after))
    print("pending", len(tasks), flush=True)
    if tasks:
        with Pool(args.workers, prepare, maxtasksperchild=36) as pool:
            for step, (counts, m) in enumerate(pool.imap_unordered(verify, tasks), 1):
                d.update(counts)
                gaps += m
                if step % 16 == 0:
                    print(step, len(tasks), d, gaps, flush=True)
    assert sum(d.values()) + gaps == 1008000
    print("OK", d, "missing", gaps)
