"""Warm a missing local high parent using the ordinary prefix of a unit program."""

from collections import Counter
from random import Random
from unittest.mock import patch
import sys

from free_bms import parse, tables, validate
from free_port_word import opened
from free_open import E
from free_solver import normalize, simple_red
from check_free_port_word import random_input
import check_free_port_marks as marking
import check_free_port_cross as crossing
import check_free_port_limit as limiting
import free_port_marks as pm
import free_port_cross as pc
import free_port_limit as pl


def old(p):
    # evaluate() and opened() are themselves cached. Disable their public
    # lookups as well as the syntax checks during independent comparisons.
    with patch.multiple(pm, program=lambda *a: None, evaluate=lambda *a: None), patch.multiple(
        pc, suffix=lambda *a: None, opened=lambda *a: None
    ), patch.object(pl, "solve", return_value=None):
        z = normalize(p, budget=0)
        return (z.answer, simple_red(p, z.answer)) if z else (None, None)


def compare(p, stats, deep):
    units = pm.program(p)
    if units is not None:
        assert p[1][1] == 0
        v = stats[0]
        v["indirect"] += (2, 1) not in p
        v["body"] += any(u.body for u in units)
        assert pm.evaluate(pm.full(p, 2)).both == opened(units, 2, E, cold=True)
        marking.check(p, v, deep)
    if p[-1][1] == 2 and p[-1][0] > 2:
        crossing.check(p, stats[1], deep)
    elif p[-1][0] >= p[-1][1] > 2 and pm.primed(p[:-1], 2):
        with patch.object(pl, "solve", return_value=None):
            limiting.check(p, stats[2], deep)


def make(r):
    p = random_input(r)
    count = r.randrange(1, 4)

    def move(i):
        return i + count if i > 2 else i

    res = [(0, 0), (r.randrange(2), 0)]
    for i in range(1, count + 1):
        res.append((r.randrange(2, i + 2), int(i == count)))
    res.extend((move(f) if f != 1 or r.randrange(2) else 0, move(g)) for f, g in p[2:])
    return tuple(res)


def main(full):
    stats = [Counter() for _ in range(3)]
    for n in range(3, 7 if full else 6):
        for h in (0, 1):
            for p in tables(2, n, ((0, 0), (h, 0))):
                if not pm.primed(p, 2):
                    continue
                compare(
                    p, stats, n <= 5 or any(g > 2 for f, g in p) or p[-1][1] == 2 and p[-1][0] > 2
                )
        print(n, stats, flush=True)
    for h in ("00", "10"):
        p = parse("00 " + h + " 21 12 44 32")
        assert pc.solve(p).n == parse("00 11 22 21 44 41 66")
    assert not pm.program(parse("00 10 22 21"))
    assert not pm.program(parse("00 10 11 31 12 44"))
    r = Random(61231)
    for i in range(480 if full else 36):
        p = make(r)
        validate(p)
        u = pm.program(p)
        assert u
        k = i % 3
        if k == 1:
            p += ((r.choice(u).at, 2),)
        elif k == 2:
            a = r.choice([t.at for t in u if t.high <= 1])
            p += ((a, a),)
        if len(p) > 13:
            continue
        compare(p, stats, i % 9 < 3)
        if i % 120 == 119:
            print(i + 1, stats, flush=True)
    print("OK", stats)


if __name__ == "__main__":
    with patch.object(marking, "old", old), patch.object(crossing, "old", old):
        main("--full" in sys.argv)
