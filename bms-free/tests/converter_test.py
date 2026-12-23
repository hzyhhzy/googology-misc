"""Exercise the same converter used in the browser, with no lookup fallback."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / "engine"
sys.path.insert(0, str(ENGINE))

import converter
from converter import convert, convert_table, parse
from parents import depths, fmt, matrix_text, natural, standard
from free_bms import marked, tables
from marked_fast import solve as marked_solve

SAMPLE = [
    ("levels", "()(1,1)(2,2,1)", "000 111"),
    ("levels", "(0)(1)(1)", "0 1 1"),
    ("levels", "00 00 11 20", "00 11 20"),
    ("levels", "00 10 20 31", "00 11"),
    ("parents", "()(1)(2)(3,1)", "00 11"),
    ("parents", "0 0 1", "0 1"),
    ("parents", "00 00 11 22 33", "00 11 22 31 44"),
    ("parents", "00 00 11 20", "00 11 20"),
    ("free", "00 01 21", "00 10 20 10"),
    ("free", "00 10 21", "00 11"),
    ("free", "00 10 11 20 10 52 40 70", "00 11 20 30 40 50"),
    ("free", "00 11 12 33 20 32", "00 11 22 21 44 41 66"),
    ("free", "00 11 21 02 33 05", "00 11 22 11 10 55 66 55 50 99 10,10 99 90 13,0"),
    ("free", "000 111 021", "000 111 110 333 300 300"),
    ("free", "000 000 011 123", "000 110 210 300"),
    ("free", "000 010 112 212", "000 110 220"),
    ("free", "000 111 022", None),
    ("free", "000 011 222", None),
    ("free", "00 11 22 10 02 44 20", None),
]


def cases():
    for mode, s, expected in SAMPLE:
        got = convert(s, mode)
        if expected is None:
            assert got["status"] == "unknown" and "parents" not in got and "levels" not in got, got
        else:
            assert got["status"] == "ok" and got["parents"] == parse(expected), (s, expected, got)
            assert natural(got["levels"]) == got["parents"]
        yield dict(mode=mode, text=s, layout="columns"), got
    for mode, s, layout in [
        ("free", "", "columns"), ("free", "00 20", "columns"),
        ("free", "0 -1", "columns"), ("free", "00 1a", "columns"),
        ("free", "(0,,1)", "columns"), ("free", "()1", "columns"),
        ("free", "()()(", "columns"), ("free", "0 1\n0", "rows"),
        ("levels", "()(1)(2,2)", "columns"), ("parents", "00 01 21", "columns"),
        ("parents", "000 101", "columns"), ("levels", "0 2", "columns"),
        ("parents", "00 00 21", "columns"), ("free", "(0)(1)(12)", "columns"),
    ]:
        got = convert(s, mode, layout)
        assert got["status"] == "invalid" and "parents" not in got and "levels" not in got, got
        yield dict(mode=mode, text=s, layout=layout), got
    for s, layout in [("（0，0）（0，1）（2，1）", "columns"), ("0 0 2\n0 1 1", "rows")]:
        got = convert(s, "free", layout)
        assert got["parents"] == parse("00 10 20 10")
        yield dict(mode="free", text=s, layout=layout), got


def controls():
    saved = converter.solve
    try:
        for wrong in [(((0,),), ("bad height",)), (((1, 0),), ("bad parent",)),
                      (((0, 0), (0, 1)), ("not standard",)), (((0, 0),), ())]:
            converter.solve = lambda p, m: wrong
            try:
                convert("00 01 21")
            except (ValueError, RuntimeError):
                continue
            raise AssertionError("accepted unverified output")
    finally:
        converter.solve = saved


def group(pair):
    p, target = pair
    v = convert_table(p, "free")
    if target:
        assert v["parents"] == target, (p, v, target)
    if marked(p):
        assert v["parents"] == marked_solve(p).answer
    return v.get("parents"), v.get("rules", [""])[0]


def network_cases(n, expected):
    """Cross-check all previously certified three-row results, including direct bounds."""
    from free_network import Evidence, endpoints, canonical

    paths = {}
    for line in (ENGINE / f"free-network-3x{n}.jsonl").read_text("utf8").splitlines():
        route = Evidence.decode(json.loads(line))
        assert route.p not in paths
        paths[route.p] = route
    count = 0
    for p in tables(3, n):
        route = paths.pop(p, None)
        if route is not None:
            answer = route.replay()
        else:
            a, b = endpoints(p, (), ())
            answer = canonical(a) if canonical(a) == canonical(b) else None
        count += answer is not None
        yield p, answer
    assert not paths and count == expected, (len(paths), count)


def run_full(jobs):

    index = json.loads((ENGINE / "free-2x5.json").read_bytes())
    tests = [
        ("2x4", ((p, None) for p in tables(2, 4)), 576, 82),
        ("2x5", ((p, parse(index[fmt(p)][0])) for p in tables(2, 5)), 14400, 521),
        ("3x3", network_cases(3, 122), 214, 40),
        ("3x4", network_cases(4, 3157), 10568, 455),
        ("2x6-hard", ((parse(line.split("\t")[0]), parse(line.split("\t")[1]))
                      for line in (ENGINE / "free-2x6-answers.tsv").read_text().splitlines()), 640, None),
    ]
    with ProcessPoolExecutor(jobs) as pool:
        for name, data, expected, distinct in tests:
            seen = set()
            by = Counter()
            for i, (a, via) in enumerate(pool.map(group, data, chunksize=10), 1):
                if a:
                    by["ok"] += 1
                    seen.add(a)
                    if via == "chain":
                        by["chain"] += 1
                if i % 4000 == 0:
                    print(name, i, by, flush=True)
            assert by["ok"] == expected, by
            assert distinct is None or len(seen) == distinct
            print(name, i, by, "distinct", len(seen), flush=True)


def smoke():
    count = 0
    for h, n in [(1, 4), (2, 4), (3, 3), (4, 3)]:
        for p in tables(h, n):
            s = matrix_text(p)
            assert parse(s) == p
            assert parse(fmt(p)) == p
            v = convert(s, "parents")
            assert (v["status"] == "ok") == marked(p), (p, v)
            if marked(p):
                assert convert(s, "free")["parents"] == v["parents"]
                if natural(depths(p)) == p:
                    assert convert(matrix_text(depths(p)), "levels")["parents"] == v["parents"]
            count += 1
    print("checked conventions", count, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--fixtures", action="store_true")
    args = parser.parse_args()
    if args.fixtures:
        print(json.dumps(list(cases())))
    else:
        print("sample", len(list(cases())))
        controls()
        smoke()
        if args.full:
            run_full(args.jobs)
