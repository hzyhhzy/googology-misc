"""Check two successive openings, staying independent of the new solver rule."""

from __future__ import annotations
from types import SimpleNamespace
from unittest.mock import patch
from free_bms import expand, fmt, parse, tables
from free_port import glue
import free_solver

from collections import Counter
from random import Random
from check_free_open import actual
from free_anchored import evaluate, solve, red, accepts
from free_projection import projection
from free_solver import normalize, simple_red
from free_open import E
from free_open_high import lift, specialize
from free_fan import o
from arithmetic import next_epsilon
from parents import standard


def compare(p, stats, deep=False, terms=False):
    a = evaluate(p)
    if a is None:
        return
    stats["inputs"] += 1
    x = red(p)
    z = solve(p)
    assert standard(x)
    v = normalize(p, budget=0)
    if v:
        stats["known"] += 1
        if r := simple_red(p, v.answer):
            assert x == r, ("X", fmt(p), fmt(x), fmt(r))
            stats["red"] += 1
        if z:
            assert z.n == v.answer, ("N", fmt(p), fmt(z.n), fmt(v.answer))
            stats["rank"] += 1
        assert x <= v.answer
    if z:
        assert standard(z.n)
        stats["solved"] += 1
    if terms:
        for k in (0, 1, 2):
            q = expand(p, k)
            h = normalize(q, budget=0)
            if h:
                if z:
                    assert h.answer < z.n, ("term", fmt(p), k, fmt(h.answer), fmt(z.n))
                    stats["terms"] += 1
                if r := simple_red(q, h.answer):
                    assert r <= x, ("head term", fmt(p), k, fmt(r), fmt(x))
                    stats["head terms"] += 1
    if not deep:
        return
    d = next_epsilon(E)
    for r, t in zip(a, evaluate(p, 2, d)):
        assert specialize(lift(o.read_standard(r)), o.read_standard(d)) == o.read_standard(t), (
            "S",
            fmt(p),
            fmt(r),
            fmt(t),
        )
        stats["base"] += 1
    q = actual(p, E)
    marks = set()
    i = 1
    for f, g in p[1:]:
        if i > 1 and f == 1:
            marks.add(i)
        i += len(E) if g == 1 else 1
    for m, r in (({1}, a.head), (marks, a.mark), (marks | {1}, a.both)):
        v = projection(q, m, complete_small=False)
        if v is not None:
            assert v == r, ("open", fmt(p), fmt(q), m, fmt(r), fmt(v))
            stats["open"] += 1
    w = normalize(q, budget=0)
    if w:
        t = evaluate(p[:1] + tuple((f or 1, g) for f, g in p[1:])).both
        assert t == w.answer, ("O", fmt(p), fmt(q), fmt(t), fmt(w.answer))
        stats["full"] += 1


def randtable(r, n):
    p = ((0, 0), (r.randrange(2), 1))
    b = None
    for i in range(3, n + 1):
        anchors = [j for j, c in enumerate(p, 1) if c[1] == 2]
        g = r.choice([0, 1] + [2] * (1 if b else 4) + ([b] * 4 if b else []))
        f = r.choice([0, 1, 2] + (anchors if g <= 2 else []) + ([b, b] if b and g != 2 else []))
        if g == 2:
            b = i
        elif f > 2 and f != b:
            b = None
        p += ((f, g),)
    assert accepts(p), p
    return p


def prefix(q, stats):
    for a in (parse("00 01 00"), parse("00 11 11 00"), parse("00 11 21")):
        old = normalize(a, budget=0).answer
        x = simple_red(a, old)
        p = glue(a, q)
        y = red(p, len(a) + 1, x)
        z = solve(p, len(a) + 1, old, x)
        assert standard(y)
        v = normalize(p, budget=0)
        if v:
            assert y <= v.answer
            if r := simple_red(p, v.answer):
                assert y == r, ("prefix red", fmt(p), fmt(y), fmt(r))
                stats["prefix red"] += 1
            if z:
                assert z.n == v.answer, ("prefix", fmt(p), fmt(z.n), fmt(v.answer))
                stats["prefix"] += 1


def main(full):
    stats = Counter()
    for n in range(2, 7 if full else 6):
        for h in (0, 1):
            for p in tables(2, n, ((0, 0), (h, 1))):
                if not accepts(p):
                    continue
                deep = n <= 5 or any(g > 2 for f, g in p)
                compare(p, stats, deep, deep and (n < 6 or p[-1][1] > 2 and p[3][1] == 3))
        print(n, stats, flush=True)
    r = Random(5834109)
    for i in range(2500 if full else 120):
        p = randtable(r, r.randrange(7, 11))
        compare(p, stats, i % 2 == 0, i % 17 == 0)
        if i % 19 == 0:
            prefix(p, stats)
        if i % 5 == 0:
            a = evaluate(p)
            for d in (parse("00 11 21"), parse("00 11 22")):
                for j, k in zip(a, evaluate(p, 2, d)):
                    assert specialize(
                        lift(o.read_standard(j)), o.read_standard(d)
                    ) == o.read_standard(k), ("S", fmt(p), fmt(j), fmt(k))
                    stats["base high"] += 1
        if (i + 1) % 500 == 0:
            print(i + 1, stats, flush=True)
    for l, ans in [
        ("00 11 22 33 20 13", "00 11 22 33 22 21 66 77 66 60"),
        ("00 01 12 33 13 23", "00 11 22 33 30"),
        ("00 11 02 10 33 22", "00 11 22 21 44"),
    ]:
        z = solve(parse(l))
        assert z.n == z.x == parse(ans)
    for l in ("00 11 22 33 44", "00 11 12 12 33", "00 11 12 32 30 44", "00 11 10 33 42"):
        assert not accepts(parse(l)), l
    print("OK", stats)


def disabled(*args, **kwargs):
    return None


if __name__ == "__main__":
    import sys

    other = SimpleNamespace(accepts=disabled, solve=disabled, red=disabled)
    with patch.object(free_solver, "free_anchored", other, create=True):
        main("--full" in sys.argv)
