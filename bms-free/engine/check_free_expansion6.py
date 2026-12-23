"""Cross-check the six-column index by comparisons and alternative computations.

A failed, over-width or incomplete secondary search contributes no evidence.
Confirm that a changed index matches check_free_census6.py first.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from multiprocessing import Pool
from pathlib import Path

from check_free_census6 import DIR, DATA, records
from check_free_solver import alternatives, answer, interval
from free_bms import Row, parse, fmt, expand, tables, control
from free_bounds import shorten, shorten_top
from free_duplicate import copies, folds
from free_contract import candidates

values = []
small = {}
names = {}


def pos(p: Row) -> int:
    i = 0
    for r, (x, y) in enumerate(p, 1):
        assert 0 <= x < r and 0 <= y < r
        i = (i * r + x) * r + y
    return i


def prepare():
    for k, value, _ in records(DATA):
        if value not in names:
            names[value] = parse(value)
        values.append(names[value])
    assert len(values) == 518400
    data = json.loads((DIR / "free-2x5.json").read_bytes())
    small.update((parse(k), parse(v[0])) for k, v in data.items())


def look(p, width, budget):
    if len(p) == 6:
        return values[pos(p)]
    if len(p) == 5:
        return small[p]
    if len(p) <= width:
        return answer(p, budget)
    return None


def more(p, duplicate):
    yield from alternatives(p)
    for q, _ in folds(p):
        yield "fold", q
    if duplicate:
        for q, _ in copies(p):
            yield "copy", q


def verify(job):
    folder, i, prefix, width, budget, duplicate = job
    d = Counter()
    for j, p in enumerate(tables(2, 6, prefix)):
        assert pos(p) == i * 900 + j
        a = values[pos(p)]
        d["inputs"] += 1
        last = None
        for k in range(3) if control(p[-1]) else (0,):
            q = expand(p, k)
            t = look(q, width, budget)
            if t is not None:
                assert (last is None or last < t) and t < a, ("term", p, a, k, t, last)
                last = t
                d[f"term{k}"] += 1
            else:
                d["long" if len(q) > width else "unknown"] += 1
        for tag, pairs in (("low", shorten), ("high", shorten_top), ("contract", candidates)):
            for q, _, _ in pairs(p):
                v = look(q, width, budget)
                assert v is not None and v <= a, (tag, p, a, q, v)
                d[tag] += 1
        if bounds := interval(p):
            for k, q in enumerate(bounds):
                v = look(q, width, budget)
                if v is not None:
                    assert a <= v if k else v <= a, ("bracket", k, p, a, q, v)
                    d["bracket"] += 1
        for tag, q in more(p, duplicate):
            if q == p:
                continue
            v = look(q, width, budget)
            if v is not None:
                assert v == a, (tag, p, a, q, v)
                d["same-" + tag] += 1
            else:
                d["skip-" + tag] += 1
    assert d["inputs"] == 900
    path = folder / f"{i:03d}.json"
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(d, sort_keys=True), encoding="ascii")
    tmp.replace(path)
    return i, d


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--workers", type=int, default=4)
    cli.add_argument("--width", type=int, default=15)
    cli.add_argument("--budget", type=int, default=0)
    cli.add_argument("--copies", action="store_true")
    cli.add_argument(
        "--resume",
        action="store_true",
        help="only after an interruption with the same code and arguments",
    )
    cli.add_argument("--prefix", type=int, nargs="+", help="selected part numbers (0-575)")
    args = cli.parse_args()
    stamp = sha256(DATA.read_bytes()).hexdigest()[:12]
    folder = DIR / f".audit6-{stamp}-{args.width}-{args.budget}-{int(args.copies)}"
    folder.mkdir(exist_ok=True)
    jobs = []
    total = Counter()
    for i, p in enumerate(tables(2, 4)):
        if args.prefix and i not in args.prefix:
            continue
        path = folder / f"{i:03d}.json"
        if args.resume and path.exists():
            total.update(json.loads(path.read_bytes()))
        else:
            jobs.append((folder, i, p, args.width, args.budget, args.copies))
    print("pending", len(jobs), flush=True)
    if jobs:
        with Pool(args.workers, prepare, maxtasksperchild=32) as pool:
            for n, (index, d) in enumerate(pool.imap_unordered(verify, jobs), 1):
                total.update(d)
                if n % 16 == 0 or len(jobs) < 10:
                    print(n, "/", len(jobs), "last", index, total["inputs"], flush=True)
    if not args.prefix:
        assert total["term0"] == total["inputs"] == 518400
        assert sum(total[x] for x in ("term1", "term2", "long", "unknown")) == 2 * (518400 - 14400)
    print("OK", total)


if __name__ == "__main__":
    main()
