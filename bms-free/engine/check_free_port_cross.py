"""Independent comparisons for an active final cut back across unit boundaries."""

from __future__ import annotations

from collections import Counter
from random import Random
from unittest.mock import patch

from arithmetic import next_epsilon
from check_free_open import actual
from check_free_port_word import random_input
from free_bms import expand, fmt, parse, tables
from free_fan import o
from free_open import E
from free_open_high import lift, specialize
from free_port_marks import program
from free_projection import projection
from free_solver import normalize, simple_red
from parents import standard
import free_port_cross as pc


def old(p):
    with patch.object(pc, "opened", return_value=None), patch.object(
        pc, "suffix", return_value=None
    ):
        v = normalize(p, budget=0)
        return (v.answer, simple_red(p, v.answer)) if v else (None, None)


def check(p, stats, deep):
    a = pc.opened(p)
    if not a:
        return
    stats["inputs"] += 1
    x, y = pc.red(p), pc.solve(p)
    assert standard(x)
    n, r = old(p)
    if r:
        assert x == r, (fmt(p), fmt(x), fmt(r))
        stats["head"] += 1
    if n:
        assert x <= n
    if y:
        assert standard(y.n) and x == y.x
        stats["solved"] += 1
        if n:
            assert y.n == n, (fmt(p), fmt(y.n), fmt(n))
            stats["rank"] += 1
    if not deep:
        return
    d = next_epsilon(E)
    for v, w in zip(a, pc.opened(p, 2, d)):
        assert specialize(lift(o.read_standard(v)), o.read_standard(d)) == o.read_standard(w)
        stats["base"] += 1
    q = actual(p, E)
    marks = set()
    start = 1
    for f, g in p[1:]:
        if start > 1 and f == 1:
            marks.add(start)
        start += len(E) if g == 1 else 1
    for selected, value in (({1}, a.head), (marks, a.mark), (marks | {1}, a.both)):
        z = projection(q, selected, complete_small=False)
        if z is not None:
            assert z == value, (fmt(p), fmt(q), selected, fmt(z), fmt(value))
            stats["colours"] += 1
    if len(q) < 14:
        n, _ = old(q)
        if n:
            assert n == pc.opened(pc.positive(p)).both, (fmt(p), fmt(q), fmt(n))
            stats["physical"] += 1
    if y and len(p) <= 7:
        for k in range(3):
            t, r = old(expand(p, k))
            if t:
                assert t < y.n
                stats["term"] += 1
            if r:
                assert r <= y.x
                stats["head_term"] += 1


def main(full):
    stats = Counter()
    for n in range(4, 7 if full else 6):
        for h in (0, 1):
            for q in tables(2, n - 1, ((0, 0), (h, 1))):
                for u in program(q) or ():
                    check(q + ((u.at, 2),), stats, n < 6 or any(g > 2 for f, g in q))
        print(n, stats, flush=True)
    r = Random(908433)
    for i in range(1200 if full else 100):
        q = tuple(((0 if f == 1 and r.randrange(2) else f), g) for f, g in random_input(r))
        u = program(q)
        if u:
            check(q + ((r.choice(u).at, 2),), stats, i % 5 == 0)
        if (i + 1) % 200 == 0:
            print(i + 1, stats, flush=True)
    for text, value in [
        ("00 11 12 33 20 32", "00 11 22 21 44 41 66"),
        ("00 01 21 12 44 32", "00 11 22 21 44 41 66"),
        ("00 11 12 33 22 32", "00 11 22 32"),
        ("00 11 02 33 21 32", "00 11 22"),
    ]:
        y = pc.solve(parse(text))
        assert y and y.x == y.n == parse(value)
    assert not pc.solve(parse("00 11 12 33 32"))
    assert not pc.solve(parse("00 11 12 33 20 42"))
    print("OK", stats)


if __name__ == "__main__":
    import sys

    main("--full" in sys.argv)
