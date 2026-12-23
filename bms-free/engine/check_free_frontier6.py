"""Check lower witnesses for the 640 outstanding 2-by-6 cases at zeta_omega."""

from collections import Counter
from pathlib import Path
from sys import argv

from free_bms import parse, validate, fmt
from free_bounds import lower, shorten, relaxation
from free_solver import normalize
from parents import standard

F = parse("00 11 21 30")
D = parse("00 11 22")
DATA = Path(__file__).with_name("free-2x6-frontier.tsv")


def cases():
    for line in DATA.read_text(encoding="ascii").splitlines():
        p, q, a = map(parse, line.split("\t"))
        yield p, q, a


def verify():
    seen = set()
    by_type = Counter()
    for p, q, a in cases():
        assert len(p) == 6 and validate(p) == 2 and p not in seen
        seen.add(p)
        if p[:-1] == q:
            kind = "prefix"
        elif any(v == q for v, *_ in lower(p)):
            kind = "erasure"
        else:
            assert any(v == q for v, *_ in shorten(p)) and relaxation(q, p), fmt(p)
            kind = "shortcut"
        got = normalize(q, budget=0)
        assert got and got.answer == a and standard(a) and a >= F, (fmt(p), fmt(q), fmt(a))
        by_type[kind, a >= D] += 1
    print(len(seen), by_type, flush=True)
    assert len(seen) == 640 and sum(v for (_, large), v in by_type.items() if large) == 583


def progress(budget):
    counts = Counter()
    for p, _, a in cases():
        got = normalize(p, budget=budget)
        if got:
            assert got.answer >= a and standard(got.answer), (p, got)
            counts[got.proof[0]] += 1
            print(fmt(p), "->", fmt(got.answer), got.proof, flush=True)
    print(sum(counts.values()), counts)


if __name__ == "__main__":
    verify()
    if "--solve" in argv:
        progress(int(argv[argv.index("--solve") + 1]))
