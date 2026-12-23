"""Compare the opened projections, two epsilon bases, and unmodified physical inputs."""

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
from free_port_word import opened
from free_projection import projection
from free_solver import normalize, simple_red
from parents import standard
import free_port_marks as pm


# Disable both lookups through the shared structural test during independent comparisons.
def old(p):
    with patch.object(pm, "program", return_value=None):
        v = normalize(p, budget=0)
        return (v.answer, simple_red(p, v.answer)) if v else (None, None)


def ground(p, d, stats):
    q = actual(p, d)
    a = pm.evaluate(p, d=d)
    marks = set()
    start = 1
    for f, g in p[1:]:
        if start != 1 and f == 1:
            marks.add(start)
        start += len(d) if g == 1 else 1
    for selected, answer in (({1}, a.head), (marks, a.mark), (marks | {1}, a.both)):
        z = projection(q, selected, complete_small=False)
        if z is not None:
            assert z == answer, (fmt(p), fmt(q), selected, fmt(z), fmt(answer))
            stats["colours"] += 1
    if m := projection(q, {i for i, (f, _) in enumerate(q, 1) if not f}, complete_small=False):
        assert opened(pm.program(p), d=d, cold=not p[1][1]) == m
        stats["opened"] += 1


def check(p, stats, deep):
    b = pm.evaluate(p)
    if not b:
        return
    stats["inputs"] += 1
    x = pm.red(p)
    y = pm.solve(p)
    assert standard(x)
    n, r = old(p)
    if y:
        stats["solved"] += 1
        if n:
            assert y.n == n, (fmt(p), fmt(y.n), fmt(n))
            stats["rank"] += 1
    if r:
        assert x == r, (fmt(p), fmt(x), fmt(r))
        stats["head"] += 1
    if n:
        assert x <= n
    if deep:
        d = next_epsilon(E)
        for l, r in zip(b, pm.evaluate(p, 2, d)):
            assert specialize(lift(o.read_standard(l)), o.read_standard(d)) == o.read_standard(r)
            stats["base"] += 1
        ground(p, E, stats)
        for j in range(3):
            u = expand(p, j)
            c = pm.red(u)
            if c:
                assert c <= x, (fmt(p), fmt(x), fmt(u), fmt(c))
                stats["term"] += 1
            if y and (v := pm.solve(u)):
                assert v.n < y.n
                stats["rank_terms"] += 1


def main(full):
    stats = Counter()
    for n in range(2, 7 if full else 6):
        for h in (0, 1):
            for p in tables(2, n, ((0, 0), (h, 1))):
                if all(f for f, g in p[1:]):
                    continue
                check(p, stats, n <= 5 or any(g > 2 for f, g in p))
        print(n, stats, flush=True)
    r = Random(2123423)
    for i in range(1000 if full else 120):
        p = tuple(((0 if f == 1 and r.randrange(2) else f), g) for f, g in random_input(r))
        assert pm.program(p) is not None
        check(p, stats, i % 5 == 0)
        if (i + 1) % 200 == 0:
            print(i + 1, stats, flush=True)
    for text, value in [
        ("00 11 02 33 21 30", "00 11 21 30"),
        ("00 01 02 33 12 55", "00 11 22"),
        ("00 11 02 33 22 31", "00 11 22 31"),
    ]:
        z = pm.solve(parse(text))
        assert z and z.x == z.n == parse(value)
    assert pm.red(parse("00 11 02 33")) == E
    assert pm.solve(parse("00 11 02 33")) is None
    print("OK", stats)


if __name__ == "__main__":
    import sys

    main("--full" in sys.argv)
