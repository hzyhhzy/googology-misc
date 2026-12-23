"""Test successful delayed lower bounds before and after one block comparison."""

import sys
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from random import Random
from free_bms import tables, fmt
from free_return_norm import search, stretches
from free_solver import marked_nf, normalize
from free_envelope import ceiling
from free_return import accept

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def cases(full):
    for n, h in [(5, 2), (3, 3)] + ([(4, 3), (3, 4)] if full else []):
        yield from tables(h, n)
    z = Random(82341)
    for _ in range(6000 if full else 300):
        h = z.randint(2, 5)
        n = z.randint(4, 6)
        yield tuple(tuple(z.randrange(i) for _ in range(h)) for i in range(1, n + 1))


def check(full, lean):
    d = Counter()
    examples = []
    for p in cases(full):
        d["input"] += 1
        m = search(p, only_new=True)
        if m:
            d["new"] += 1
            examples.append(m)
            if v := normalize(p, budget=0):
                assert v.answer == m.answer, (p, v, m)
                d["solver"] += 1
        for q, w in stretches(p):
            d["stretch"] += 1
            assert accept(q, p, w)
        if len(p) <= 5 and not m:
            v = search(p)
            if v:
                d["old"] += 1
                assert v.answer == marked_nf(ceiling(p))
    assert d["new"] >= 3
    print(d, flush=True)
    if lean:
        payload = []
        for v in examples[:20]:
            record = v.wire()
            payload.append((record, v.answer))
            p, (a, (s, (f, rest))) = record
            invalid = (p, (a, (s, ((1,) + f[1:], rest))))
            payload.append((invalid, None))
        data = "".join(json.dumps(r) + "\n" for r, _ in payload)
        results = build.run("ReturnNormProbe", data)
        for line, (r, expected) in zip(results, payload, strict=True):
            assert json.loads(line) == json.loads(json.dumps(expected)), (r, line, expected)
            d["lean-reject" if expected is None else "lean-pass"] += 1
    print("OK", d)
    for v in examples[:6]:
        print(fmt(v.p), "->", fmt(v.answer))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true")
    cli.add_argument("--full", action="store_true")
    args = cli.parse_args()
    check(args.full, args.lean)
