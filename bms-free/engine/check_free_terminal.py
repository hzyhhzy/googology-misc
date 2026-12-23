"""Independent old readers and finite trials for the terminal comparison."""

from collections import Counter
from random import Random
from sys import argv
from unittest.mock import patch

from free_bms import expand, tables, parse, fmt
from free_decide import opened
from free_fan import o, steps, Entry
import free_terminal
from free_terminal import endpoints
from free_solver import normalize
from parents import standard
from check_free_frontier6 import cases


def checks(p, counts, old):
    t = endpoints(p)
    if not t:
        return
    a, b = t
    counts["intervals"] += 1
    counts["equal"] += a == b
    assert standard(a) and standard(b) and a <= b
    if old:
        z = normalize(p, budget=0)
        if z:
            assert a <= z.answer <= b, (p, a, z, b)
            counts["known"] += 1
        if y := normalize(expand(p, 0), budget=0):
            assert y.answer < b, (p, y, b)
            counts["prefix"] += 1
    # A packet with weights 1, 2, omega, epsilon_0, zeta_0 represented by
    # ordinary finite entries in the formal single-root reader.
    q = opened(p[:-1]).table
    if max(g for f, g in q) > 1:
        q = tuple((g, 0) if g > 1 else (f, g) for f, g in q)
    for z in WEIGHTS:
        if o.cmp(z, o.read_standard(b)) >= 0:
            break
        w = tuple(Entry(f, bool(g)) for f, g in q[1:]) + (Entry(p[-1][0] - 1, False, z, True),)
        v = list(steps(w))[-1]
        assert v.red() < b, (p, b, v)
        counts["trials"] += 1


WEIGHTS = tuple(o.read_standard(parse(x)) for x in ("00", "00 00", "00 10", "00 11", "00 11 21"))


def samples(total):
    r = Random(953351)
    for _ in range(total):
        n = r.randrange(4, 15)
        p = [(0, 0), (r.randrange(2), 0)]
        for i in range(3, n):
            f = r.randrange(i)
            g = r.choice((0, 2, r.randint(2, i - 1)))
            if g > 2:
                f = r.randrange(2)
            p.append((f, g))
        p.append((r.randrange(3, n), 1))
        yield tuple(p)


def frontier():
    s = [p for p, q, l in cases() if free_terminal.solve(p)]
    assert len(s) == 4
    for p in s:
        z = free_terminal.solve(p)
        assert z == parse("00 11 21 31")
        print(fmt(p), fmt(z), flush=True)


if __name__ == "__main__":
    full = "--full" in argv
    frontier()
    with patch.object(free_terminal, "solve", lambda p: None):
        for n in [5, 6] if full else [5]:
            S = Counter()
            for p in tables(2, n):
                if p[-1][1] == 1:
                    checks(p, S, True)
            print(n, S, flush=True)
        S = Counter()
        for p in samples(14000 if full else 1000):
            checks(p, S, False)
        print("random", S, flush=True)
