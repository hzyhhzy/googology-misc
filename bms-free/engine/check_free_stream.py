"""Check the period certificates, termwise relabeling, and rejected controls."""

from collections import Counter
from pathlib import Path
import json
import sys
from random import Random

from free_bms import tables, expand, validate, parse
from free_stream import alternatives, witness, template
from free_row_le import witness as one

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def check(full, lean):
    todo = []
    counts = Counter()
    rnd = Random(354738)

    def flush():
        if todo and lean:
            out = build.run("StreamProbe", "".join(json.dumps(w) + "\n" for w, e in todo))
            for v, (w, e) in zip(out, todo, strict=True):
                assert json.loads(v) is e, (w, e, v)
        todo.clear()

    def emit(w, e=True):
        counts["pass" if e else "reject"] += 1
        todo.append((w, e))
        if len(todo) >= 12000:
            flush()
            print(counts, flush=True)

    def test(p, q):
        w = witness(p, q)
        assert w, (p, q)
        validate(q)
        emit(w)
        if not one(p, q):
            counts["period_only"] += 1
        if counts["pass"] % 41 == 0:
            for k in (0, 1, 2, 4, 11):
                a, b = expand(p, k), expand(q, k)
                assert one(a, b), (p, q, k, a, b)
                counts["subcomparisons"] += 1
            if w[1][1][1]:
                wrong = witness(p, q)
                wrong[1][1][1].clear()
                emit(wrong, False)

    for h, n in [(2, 5), (3, 4), (4, 3)] if full else [(2, 3), (3, 3)]:
        for p in tables(h, n):
            counts["inputs"] += 1
            if not any(p[-1]):
                continue
            u, a = template(p)
            assert a == expand(p, 1, limit=n)
            assert witness(p, p)
            for q in alternatives(p):
                test(p, q)
    for _ in range(600 if full else 40):
        h, n = rnd.randint(1, 7), rnd.randint(2, 9)
        p = tuple(
            tuple(rnd.randrange(i) if rnd.random() < 0.5 else 0 for _ in range(h))
            for i in range(1, n + 1)
        )
        if not any(p[-1]):
            continue
        test(p, p)
        for q in alternatives(p, complete=False):
            counts["random_compact"] += 1
            test(p, q)
    # A different root cannot be certified even with matching zero seams.
    a, b = parse("00 00 01"), parse("00 00 02")
    assert witness(a, b) is None
    emit((a, (b, witness(a, a)[1][1])), False)
    flush()
    print("OK", counts, "lean", lean)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--lean", action="store_true")
    args = cli.parse_args()
    check(args.full, args.lean)
