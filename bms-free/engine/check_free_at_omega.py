from __future__ import annotations
import json
from collections import Counter
from free_at_omega import (
    AT,
    LOW,
    ZERO,
    MID,
    TIMES,
    HIGH,
    D,
    DW,
    FIRST,
    UNBOUNDED,
    grade,
    classify,
    projection,
)
from random import Random
from pathlib import Path
from sys import argv
from free_finite import feedback
from free_frontier import earliest
from free_bms import tables, parse, turn, fmt, expand
from free_projection import projection as old
from free_frontier import diff

c = Counter()


def expected(a):
    return (
        ZERO
        if not a
        else LOW if a < D else AT if a == D else MID if a < DW else TIMES if a == DW else HIGH
    )


def check(p, m, b, a):
    try:
        g = classify(p, m, b)
    except Exception:
        print("fail", fmt(p), m, b, fmt(a), flush=True)
        raise
    d = expected(a)
    assert g == d, (p, m, b, g, d, a)
    if g != HIGH:
        if m is None:
            m = {i for i, (f, _) in enumerate(p, 1) if not f}
        q = projection(p, m, b)
        assert q == a, (p, m, b, q, a)
    c["known", g] += 1


def test(p, m, b):
    n = len(p)
    y = classify(p, m, b)
    assert (y >= AT) == (grade(p, m, b) == UNBOUNDED), (p, m, b, y)
    c["random", y] += 1
    f, g = p[-1]
    if not (f or g):
        return
    a = g or f
    q = turn(p)
    marks = m | {i + n - a for i in m if a < i < n or i == a and not g}
    if n in m:
        marks |= {len(q)}
    z = classify(q, marks, b)
    assert y == z, (p, m, b, y, q, marks, z)
    c["turn"] += 1
    if feedback(p) and g != 1 and earliest(p, n - 1) == (1, 1):
        c["feed", classify(p, FIRST)] += 1
    if y in [AT, TIMES] and b == 0:
        r = expand(p, 1)
        a = classify(r, marks - {len(q)}, b)
        assert a <= y and (a < y or classify(p, m, n - 1) != y), (p, m, b, y, r, marks)


def examples():
    for key in (
        "00 00 12 33 20 31",
        "00 00 20 12 44 31",
        "00 10 12 33 20 31",
        "00 10 20 12 44 31",
    ):
        p = parse(key)
        assert classify(p) == classify(p, FIRST) == AT
        assert classify(turn(p)) == AT
        for j in range(5):
            q = expand(p, j)
            assert grade(q) == grade(q, FIRST) != UNBOUNDED
            c["graded children"] += 1


if __name__ == "__main__":
    full = "--full" in argv
    examples()
    rng = Random(96432564)
    for j, (key, (z, v)) in enumerate(
        json.loads(Path(__file__).with_name("free-2x5.json").read_text(encoding="utf8")).items(), 1
    ):
        if not full and j % 20:
            continue
        p = parse(key)
        check(p, None, 0, parse(z))
    print(c, flush=True)
    for j, p in enumerate(tables(2, 5)):
        if not full and j % 32:
            continue
        for i, (f, _) in enumerate(p, 1):
            if f:
                continue
            m = frozenset({i})
            x = old(p, m, complete_small=False)
            if x is None:
                continue
            check(p, m, 0, x)
            b = old(p[:-1], m - {5}, complete_small=False)
            if b is not None:
                check(p, m, 4, diff(b, x))
    print(c)
    for j in range(30000 if full else 500):
        n = rng.randint(4, 10)
        p = tuple(
            (
                rng.randrange(i) if rng.randrange(4) else 0,
                rng.randrange(i) if rng.randrange(4) else 0,
            )
            for i in range(1, n + 1)
        )
        m = frozenset(
            i for i, (f, _) in enumerate(p, 1) if not f and rng.randrange(2)
        ) or frozenset({1})
        b = rng.randrange(n) if j % 2 else 0
        try:
            test(p, m, b)
        except:
            print("failure", j, fmt(p), m, b, flush=True)
            raise
        if j % 5000 == 4999:
            print(j + 1, c, flush=True)
    print(c)
