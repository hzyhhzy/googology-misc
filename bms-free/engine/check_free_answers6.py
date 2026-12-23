"""Replay exact answers to the earlier 640 hard two-row inputs.

Costs are search parameters for each such input, not rank estimates.
Missing rows in the answer file remain open. Print those with --open.
"""

import sys
from collections import Counter
from pathlib import Path
from argparse import ArgumentParser

from check_free_frontier6 import cases
from free_bms import fmt, parse, control, expand, validate
from free_solver import normalize, marked_nf
from parents import standard

ANSWERS = Path(__file__).with_name("free-2x6-answers.tsv")


def load(path=ANSWERS):
    found = {}
    for line in path.read_text(encoding="ascii").splitlines():
        ps, answer, budget, margin = line.split("\t")
        p, a = parse(ps), parse(answer)
        assert fmt(p) == ps and fmt(a) == answer
        assert p not in found and validate(p) == 2 and len(p) == 6
        assert validate(a) == 2 and standard(a) and marked_nf(a) == a
        found[p] = a, int(budget), int(margin)
    return found


def check_terms(p, a, d):
    prev = ()
    for k in range(3) if control(p[-1]) else range(1):
        x = expand(p, k)
        v = normalize(x, budget=0)
        if v:
            assert prev < v.answer < a, (fmt(p), k, prev, v, a)
            prev = v.answer
            d["terms"] += 1
            if not control(p[-1]):
                assert prev + (p[-1],) == a


def line(p, a, budget, margin):
    return "\t".join((fmt(p), fmt(a), str(budget), str(margin)))


def run(args):
    lower = {p: a for p, q, a in cases()}
    recorded = load(args.answers)
    assert len(lower) == 640 and recorded.keys() <= lower.keys()
    d = Counter()
    if args.open:
        for p in lower:
            if p not in recorded:
                print(fmt(p))
        return
    if args.search:
        budget, margin = args.search
        assert min(budget, margin) >= 0
        for p in lower:
            if p in recorded:
                continue
            v = normalize(p, budget=budget, margin=margin)
            if v:
                assert lower[p] <= v.answer and marked_nf(v.answer) == v.answer
                check_terms(p, v.answer, d)
                print(line(p, v.answer, budget, margin), flush=True)
                d["new"] += 1
            d["attempted"] += 1
            if d["attempted"] % 10 == 0:
                print(d, file=sys.stderr, flush=True)
        print("done", d, file=sys.stderr)
        return
    for p, (a, budget, margin) in recorded.items():
        assert lower[p] <= a
        v = normalize(p, budget=budget, margin=margin)
        assert v and v.answer == a, (fmt(p), fmt(a), budget, margin, v)
        if not args.no_terms:
            check_terms(p, a, d)
        d["checked"] += 1
        d[budget, margin] += 1
        if d["checked"] % 25 == 0:
            print(d, flush=True)
    print("OK", d, "left", len(lower) - len(recorded))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--answers", type=Path, default=ANSWERS)
    cli.add_argument("--no-terms", action="store_true")
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--open", action="store_true")
    group.add_argument("--search", type=int, nargs=2, metavar=("BUDGET", "MARGIN"))
    run(cli.parse_args())
