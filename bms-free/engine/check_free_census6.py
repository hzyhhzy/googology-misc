"""Reproducible two-row census and exhaustive edge-erasure checks.

Run --build to recompute every answer with the default normalizer.
Without it verify the compressed record and the neighboring inequalities.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from itertools import zip_longest
import json
from pathlib import Path

from check_free_answers6 import load
from free_bms import tables, marked, parse, fmt, validate, control
from free_solver import normalize, marked_nf
from parents import standard

DIR = Path(__file__).resolve().parent
DATA = DIR / "free-2x6.tsv.gz"
PARTS = DIR / ".census6"


def part(job):
    number, prefix = job
    entries = []
    missing = []
    d = Counter()
    for p in tables(2, 6, prefix):
        if v := normalize(p):
            a = v.answer
            assert validate(a) == 2 and standard(a) and parse(fmt(a)) == a
            route = " -> ".join(v.proof)
            d["ok"] += 1
            d["widen"] += route.startswith("widen(")
            entries.append("\t".join((fmt(p), fmt(a), route)) + "\n")
        else:
            missing.append(fmt(p))
    assert len(entries) + len(missing) == 14400
    if missing:
        print("UNKNOWN", number, len(missing), missing[:15], flush=True)
    else:
        target = PARTS / f"{number:02d}.tsv"
        tmp = target.with_suffix(".tmp")
        tmp.write_bytes("".join(entries).encode("ascii"))
        tmp.replace(target)
    print("part", number, d, flush=True)
    return missing


def build(args):
    PARTS.mkdir(exist_ok=True)
    jobs = [
        (j, p)
        for j, p in enumerate(tables(2, 3))
        if not args.resume or not (PARTS / f"{j:02d}.tsv").is_file()
    ]
    missing = []
    if jobs:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for gap in pool.map(part, jobs):
                missing.extend(gap)
    if missing:
        (PARTS / "missing.txt").write_bytes(("\n".join(missing) + "\n").encode("ascii"))
        raise RuntimeError(f"{len(missing)} unresolved inputs")
    tmp = PARTS / "combined.gz"
    with tmp.open("wb") as sink, gzip.GzipFile(
        filename="", mode="wb", fileobj=sink, mtime=0
    ) as out:
        for j in range(36):
            out.write((PARTS / f"{j:02d}.tsv").read_bytes())
    verify(tmp)
    tmp.replace(args.data)


def records(path):
    with gzip.open(path, "rt", encoding="ascii") as data:
        for line in data:
            p, a, proof = line.rstrip("\n").split("\t")
            yield p, a, proof


def verify(path):
    d = Counter()
    small = {
        parse(k): parse(v[0])
        for k, v in json.loads((DIR / "free-2x5.json").read_text(encoding="ascii")).items()
    }
    frontier = load()
    by_key = {}
    answers = {}
    for p, entry in zip_longest(tables(2, 6), records(path)):
        assert p and entry, (p, entry)
        key, value, proof = entry
        assert fmt(p) == key and proof and key not in by_key
        if value not in answers:
            a = parse(value)
            assert fmt(a) == value and validate(a) == 2 and standard(a) and marked_nf(a) == a
            answers[value] = a
        a = answers[value]
        if marked(p):
            assert marked_nf(p) == a
            d["marked"] += 1
        if p in frontier:
            assert frontier[p][0] == a
            d["ledger"] += 1
        z = small[p[:-1]]
        assert z < a and (control(p[-1]) or z + (p[-1],) == a)
        d["terms0"] += 1
        # In enumeration order an erasure replaces a positive digit
        # by zero, and its input has already been verified.
        for j, char in enumerate(key):
            if char not in " 0":
                m = by_key[key[:j] + "0" + key[j + 1 :]]
                assert m <= a, (p, a, j, m)
                d["edges"] += 1
                d["strict"] += m < a
        by_key[key] = a
        d["widen"] += proof.startswith("widen(")
    assert len(by_key) == 518400 and d["ledger"] == len(frontier)
    print(
        "OK", len(by_key), "distinct", len(answers), "max-width", max(map(len, answers.values())), d
    )


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--build", action="store_true")
    cli.add_argument("--workers", type=int, default=4)
    cli.add_argument(
        "--resume",
        action="store_true",
        help="reuse completed shards of an interrupted run at the same revision",
    )
    cli.add_argument("--data", type=Path, default=DATA)
    cli.add_argument("--find", nargs="+", help="display one stored result and derivation route")
    args = cli.parse_args()
    if args.build:
        build(args)
    elif args.find:
        key = fmt(parse(" ".join(args.find)))
        for p, v, r in records(args.data):
            if key == p:
                print(v)
                print(r)
                return
        cli.error("no such two-row six-column input")
    else:
        verify(args.data)


if __name__ == "__main__":
    main()
