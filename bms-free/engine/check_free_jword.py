"""Exhaust short external-J tails and compare with independent routes.

Check all intermediate relative labels after real expansions. Include long
marked clocks producing iteration counts beyond all one-row standards.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

from arithmetic import graft, translate, times_power
from free_bms import control, expand, fmt, parse, validate
from free_jword import pure, routes
from free_solver import normalize, simple_red
from free_triple import J, ONE, G, K, H, normal, seed, solve, Plan
from parents import standard, diagonal
import free_jword


def read(q):
    v = normalize(q, budget=0)
    if v:
        return v.answer


def take(p):
    return next(routes(p, read, simple_red), None)


def explicit():
    assert pure(parse("000 111 011 330"), 3, 1) is None
    assert pure(parse("000 111 011 010"), 3, 1) is None
    assert pure(parse("000 111 011 200"), 3, 1) is None
    assert pure(parse("000 111 011 000"), 3, 1) is None
    assert pure(parse("000 111 011 301"), 3, 1) is None
    for a, b in [
        ("000 111 011 300 400", "000 111 110 333 300 110 600 700"),
        ("000 111 011 300 444", "000 111 110 333 300 110 600 777"),
        ("000 111 011 310", "000 111 110 333 300 110 600 777 100"),
        ("000 110 011 300 444", "000 111"),
    ]:
        v, z = take(parse(a))
        assert v.rank == parse(b), (a, fmt(v.rank))
    for i in range(1, 14):
        q = diagonal(3, i)
        p = graft(ONE + (G, J), q, 3)
        v, z = take(p)
        ordinary = graft(ONE, q)
        assert v.steps == normal(ordinary)
        if i >= 2:
            assert v.rank == q, (i, fmt(v.rank))
    for count in (1, 2, 4, 7, 10):
        for w in ((G,), (K,), (K, G)):
            u = seed(w)
            p = ONE + w + (J,) * count
            v, z = take(p)
            assert (v.rank, v.red) == solve(Plan(1, u, count))
            p = ONE + (H,) + translate(w + (J,) * count, 1)
            v, z = take(p)
            assert (v.rank, v.red) == solve(Plan(2, u, count))


def examine(p, t, deep):
    validate(p)
    r = take(p)
    if r is None:
        t["skip"] += 1
        return
    ans, z = r
    t["ok"] += 1
    assert standard(ans.rank) and standard(ans.red) and standard(ans.steps)
    assert ans.red <= ans.rank
    b = z.root
    i = z.first
    q = z.length_table
    prefix = p[:-1] if z.replay else p
    if z.replay:
        t["terminal"] += 1
        a, z0 = take(prefix)
        assert a.red == ans.red
        attached = graft(prefix, a.red, p[-1][0])
        c, _ = take(attached)
        assert c.steps == ans.steps and times_power(c.rank, ONE) == ans.rank
        assert a.rank < c.rank < ans.rank
    if b > 1:
        t["attached"] += 1
    if deep:
        n = read(p)
        if n:
            assert n == ans.rank, ("N", fmt(p), fmt(n), fmt(ans.rank))
            t["old"] += 1
            x = simple_red(p, n)
            if x:
                assert x == ans.red, ("X", fmt(p), fmt(x), fmt(ans.red))
                t["red"] += 1
    if control(q[-1]):
        for k in range(3):
            a = expand(prefix, k)
            if len(a) >= i:
                assert pure(a, i, b) == expand(q, k), (fmt(p), k, fmt(a))
            else:
                assert not expand(q, k)
            t["commute"] += 1
    if deep:
        last = ()
        for k in range(3):
            a = expand(p, k)
            r2 = take(a)
            check = read(a) if len(a) <= 12 or not r2 else None
            if check and r2:
                assert check == r2[0].rank, (fmt(a), fmt(check), fmt(r2[0].rank))
            n = r2[0].rank if r2 else check
            if n:
                assert last < n < ans.rank, (fmt(p), k, fmt(n), fmt(ans.rank))
                last = n
                t["children"] += 1
                if check:
                    t["other child"] += 1


def short(limit):
    for n in range(limit + 1):
        data = []
        for j in range(1, n + 1):
            a = [0, 1] + list(range(3, 3 + j))
            data.append(tuple(product([0] + a[2:], a, a)))
        for suffix in product(*data):
            p = ONE + (K, J) + suffix
            yield p
            if not suffix or pure(p, 3, 1):
                for j in range(3, len(p) + 1):
                    yield p + ((j, 1, 0),)


def sampled(r):
    prefix = r.choice(
        [
            ONE,
            ONE,
            ONE + (H,),
            ONE
            + (
                G,
                H,
            ),
            ONE
            + (
                K,
                H,
            ),
        ]
    )
    w = r.choice([(K,), (K, G), (G,), (G, (2, 2, 0)), (G, (2, 2, 2)), (G, G)])
    b = len(prefix)
    p = prefix + translate(w, b - 1)
    a = len(p) + 1
    p += ((0, b, b),)
    for j in range(r.randrange(1, 6)):
        u = r.randrange(a, len(p) + 1)
        choice = r.randrange(6)
        if choice < 2:
            p += ((0, b, b),)
        elif choice < 4:
            p += ((u, 0, 0),)
        else:
            h = r.choice([1, 2, 3])
            p = graft(p, tuple((t,) * h + (0,) * (3 - h) for t in range(r.randrange(2, 4))), u)
    if b == 1 and r.randrange(3) == 0:
        p += ((r.randrange(a, len(p) + 1), 1, 0),)
    return p


def main():
    arg = ArgumentParser()
    arg.add_argument("--full", action="store_true")
    opts = arg.parse_args()
    t = Counter()
    r = Random(31837)
    with patch.object(free_jword, "routes", return_value=()):
        explicit()
        for p in short(3 if opts.full else 2):
            examine(p, t, True)
        print("short", t, flush=True)
        for i in range(2500 if opts.full else 120):
            p = sampled(r)
            examine(p, t, i % 8 == 0 and len(p) <= 10)
            if i % 500 == 499:
                print(i + 1, t, flush=True)
    print("OK", t)


if __name__ == "__main__":
    main()
