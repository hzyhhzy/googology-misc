"""Check the low word, the actual opened table, and the original expansion independently."""

from __future__ import annotations

from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

from arithmetic import next_epsilon
from check_free_open import actual
from free_bms import expand, fmt, parse
from free_fan import o
from free_open import E
from free_open_high import lift, specialize
from free_port import glue
from free_port_word import opened, solve, split
from free_solver import normalize
from parents import diagonal, standard
import free_port_word
import free_port_marks


def inputs(n):
    columns = (tuple(product(range(1, i), range(i))) for i in range(3, n + 1))
    for suffix in product(*columns):
        yield ((0, 0), (1, 1)) + suffix


def random_input(r):
    p = [(0, 0), (1, 1)]
    starts = [1, 2]
    for _ in range(r.randint(1, 4)):
        for _ in range(r.randint(0, 2)):
            starts.append(len(p) + 1)
            p.append((2, 2) if r.randrange(3) == 0 else (r.choice(starts[:-1]), r.randrange(2)))
        b = len(p) + 1
        starts.append(b)
        p.append((1, 2))
        for _ in range(r.randint(1, 3)):
            p.append((r.randint(b, len(p)), r.choice((0, 1, b, b))))
        if r.randrange(2):
            starts.append(len(p) + 1)
            p.append((2, 2))
        if r.randrange(2):
            starts.append(len(p) + 1)
            p.append((b, r.randrange(2)))
    return tuple(p)


def old(p):
    with patch.object(free_port_word, "split", return_value=None), patch.object(
        free_port_marks, "program", return_value=None
    ):
        z = normalize(p, budget=0)
    return z and z.answer


def check(p, stats, deep):
    a = solve(p)
    if not a:
        return
    stats["accepted"] += 1
    assert standard(a.n) and a.n == a.x
    if any(g >= 3 for f, g in p):
        stats["local"] += 1
    if v := old(p):
        assert v == a.n, (fmt(p), fmt(v), fmt(a.n))
        stats["agree"] += 1
    elif len(p) <= 6:
        stats["new"] += 1
    if not deep:
        return
    u = split(p)
    w = lift(o.read_standard(opened(u)))
    for d in (E, next_epsilon(E), diagonal(2, 3)):
        z = opened(u, d=d)
        assert specialize(w, o.read_standard(d)) == o.read_standard(z)
        stats["base"] += 1
        q = actual(p, d)
        if d == E or len(q) <= 9:
            if v := old(q):
                assert v == z, (fmt(p), fmt(q), fmt(v), fmt(z))
                stats["opened"] += 1
        if (p[-1][1] or p[-1][0]) > 1:
            for k in (0, 1, 2):
                assert actual(expand(p, k), d) == expand(q, k)
                stats["transport"] += 1
    for k in range(3):
        q = expand(p, k)
        v = solve(q)
        t = old(q) if len(q) <= 13 else None
        if v and t:
            assert v.n == t, (fmt(q), fmt(v.n), fmt(t))
        if v or t:
            assert (t or v.n) < a.n, (fmt(p), fmt(a.n), fmt(q), fmt(t or v.n))
            stats["terms"] += 1
    if len(p) <= 8:
        for prefix in ("00 00 10", "00 11 10", "00 10 00 30"):
            b = parse(prefix)
            # The three prefixes have first-colour counts omega, eps0*omega, omega.
            from free_fan_length import solve as fan_rank

            c = glue(b, p)
            a0 = fan_rank(b)
            t = solve(c, len(b) + 1, a0.n, a0.x)
            if v := old(c):
                assert v == t.n, (fmt(c), fmt(v), fmt(t.n))
                stats["prefix"] += 1


def pulse_check():
    """Independent flat-layer evaluation with a last replay of the whole word."""
    from free_band import State, extend, log_head

    r = Random(782365)
    for i in range(2500):
        n = r.randint(7, 13)
        p = [(0, 0), (1, 1), (1, 2)]
        m = r.randint(1, 3)
        for j in range(4, 4 + m):
            p.append((r.randint(3, j - 1), r.choice((0, 0, 3, 3))))
        starts = [1, 2, 3]
        p.append((2, 2))
        starts.append(len(p))
        for j in range(len(p) + 1, n):
            p.append(r.choice(((r.choice(starts), 0), (2, 2), (1, 2))))
            starts.append(j)
        p = tuple(p) + ((3, 0),)
        d = E if i % 3 else next_epsilon(E)
        z = opened(split(p), 2, d)
        b = extend(actual(p, d), len(d) + 1, State(d, d, log_head(d)))
        assert b and b.n == z, (fmt(p), fmt(d), fmt(z), fmt(b.n) if b else "OUTSIDE")
    print("pulse", i + 1, flush=True)


def main():
    from sys import argv

    full = "--full" in argv
    r = Random(872201)
    stats = Counter()
    for s in (
        "00 11 10 33 42",
        "00 11 12 33 40 20 40",
        "00 11 12 03",
        "00 11 12 20 33",
        "00 11 12 32",
    ):
        assert solve(parse(s)) is None, s
    assert solve(parse("00 11 12 33 20 30")).n == parse("00 11 22 21 44 40")
    assert solve(parse("00 11 12 33 22 30")).n == parse("00 11 22 30")
    for n in range(2, 7 if full else 6):
        for p in inputs(n):
            if split(p) is None:
                continue
            check(p, stats, n <= 5 or any(g >= 3 for f, g in p))
        print(n, stats, flush=True)
    for i in range(1500 if full else 90):
        p = random_input(r)
        assert split(p) is not None
        check(p, stats, i % 7 == 0)
        if (i + 1) % 250 == 0:
            print(i + 1, stats, flush=True)
    if full:
        pulse_check()
    print("OK", stats)


if __name__ == "__main__":
    main()
