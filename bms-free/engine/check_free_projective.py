"""Independent regression checks for recursive high subtrees."""

from __future__ import annotations
from collections import Counter
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

import free_solver
import free_projection
from free_bms import parse, fmt, expand, tables
from free_projective import plan, accepts, direct, solve, red, evaluate, End, UNIT
from free_projective import projection as select
from free_fan import o
from free_open import E
from free_solver import normalize, simple_red
from free_projection import projection
from free_open_high import lift, specialize
from arithmetic import next_epsilon
from parents import standard


def check(p, t, deep=False, terms=False):
    a = direct(p)
    g = accepts(p, 2)
    if not a and not g:
        return
    if a:
        assert standard(a.n) and standard(a.x)
        t["direct"] += 1
    if g:
        b = solve(p)
        y = red(p)
        assert standard(y)
        t["indirect"] += 1
        if a:
            assert y == a.x, ("red2", fmt(p), fmt(a.x), fmt(y))
            t["r2"] += 1
            if b:
                assert a == b, ("n2", fmt(p), fmt(a.n), fmt(b.n))
                t["n2"] += 1
        if b:
            t["indirect solved"] += 1
        if deep:
            c = evaluate(p, 2)
            for d in (next_epsilon(E), parse("00 11 21")):
                v = evaluate(p, 2, d)
                for u, w in zip(c, v):
                    assert specialize(
                        lift(o.read_standard(u)), o.read_standard(d)
                    ) == o.read_standard(w), ("S", fmt(p), fmt(u), fmt(w))
                    t["base"] += 1
    r = a or b
    q = a.x if a else y
    if terms and r:
        for k in range(3):
            u = expand(p, k)
            z = normalize(u, budget=0)
            if z:
                assert z.answer < r.n, ("term", fmt(p), k, fmt(r.n), fmt(z.answer))
                t["terms"] += 1
                v = simple_red(u, z.answer)
                if v:
                    assert v <= q, ("term red", fmt(p), k, fmt(v), fmt(q))
                    t["term red"] += 1
    val = normalize(p, budget=0)
    if val:
        if r:
            assert val.answer == r.n, ("N", fmt(p), fmt(r.n), fmt(val.answer))
            t["rank"] += 1
        v = simple_red(p, val.answer)
        if v:
            assert v == q, ("red", fmt(p), fmt(v), fmt(q))
            t["red"] += 1
    if a and deep:
        cols = [i for i, (f, g) in enumerate(p, 1) if not f]
        for bits in range(1, 1 << len(cols)):
            sel = frozenset(j for k, j in enumerate(cols) if bits & (1 << k))
            m = select(p, sel)
            assert m and standard(m)
            if sel == {1}:
                assert m == a.x
            if len(sel) == len(cols):
                assert m == a.n
            t["sets"] += 1
            v = projection(p, sel, complete_small=False)
            if v is not None:
                assert m == v, ("marks", fmt(p), sel, fmt(m), fmt(v))
                t["marks"] += 1


def boundaries():
    assert not accepts(parse("00 00 11 12"), 3)
    assert not accepts(parse("00 10 01 20"), 3)
    w = o.omega(o.ONE)
    assert End(w, 0).leading() == End(())
    assert End(o.add(w, w), 0).leading() == UNIT
    assert End(o.omega(w), 0).leading() == End(w, 0)
    assert End(w, 0).mul(UNIT) == End(w)
    assert End(o.omega(w), 0).mul(UNIT) == End(o.omega(w), 0)
    for n in range(2, 18):
        p = tuple((i, i) for i in range(n))
        a = direct(p)
        assert a.n == p == a.x == select(p, {1})
    for s, n in [
        ("00 01 12 02 44 33", "00 11 22 21 44 41 66"),
        ("00 01 22 11 24 55", "00 11 22"),
        ("00 01 22 33 11 25", "00 11 22 10 44 55 40 77 87 90"),
        ("00 11 22 33 14 23", "00 11 22 33 30"),
        ("00 11 12 33 20 14", "00 11 22 21 44 40 60"),
        ("00 01 22 33 20 13", "00 11 22 33 22 21 66 77 66 60"),
    ]:
        assert direct(parse(s)).n == parse(n)


def randproj(gen, n, s):
    st = [s]
    p = ((0, 0),) if s == 1 else ((0, 0), (gen.randrange(2), 1))
    for j in range(s + 1, n + 1):
        if gen.random() < 0.68:
            if len(st) > 1 and gen.random() < 0.22:
                st = st[: gen.randrange(1, len(st))]
            g = st[-1]
            f = gen.choice(list(range(s)) + st + [st[-1]] * 2)
            st.append(j)
        else:
            g = gen.randrange(s)
            f = gen.choice(list(range(s)) + st)
        p += ((f, g),)
    assert accepts(p, s)
    return p


def forest(r, n, s):
    p = ((0, 0),) if s == 1 else ((0, 0), (r.randrange(2), 1))
    ext = list(range(s + 1))
    if n >= 10 and r.random() < 0.5:
        p += ((r.choice(ext), s),)
        s += 1
        ext.append(s)
    a = s + 1
    p += ((r.choice(ext), s),)
    if len(p) + 5 <= n and r.random() < 0.65:
        p += ((r.choice(ext + [a]), a),)
        cr = a + 1
    else:
        cr = a
    while len(p) < n - 2:
        c = len(p) + 1
        p += ((r.choice(ext + [a]), s),)
        side = [c]
        for j in range(c + 1, min(n, c + r.randint(2, 5))):
            if r.random() < 0.68:
                g = side[-1]
                h = r.choice(ext + side + [a] * 5)
                side.append(j)
            else:
                h = r.choice(ext + side + [a] * 5)
                g = r.choice(ext + side)
            p += ((h, g),)
        if r.random() < 0.53:
            a = c
            cr = r.choice(side)
    while len(p) < n:
        p += ((r.choice(ext + [a, cr]), cr),)
    return p


def test_forest(full):
    r = Random(20261230)
    t = Counter()
    for i in range(14000 if full else 300):
        s = 1 + i % 2
        p = forest(r, r.randrange(6, 13), s)
        if not accepts(p, s) or not plan(p, s).links:
            continue
        t["allowed"] += 1
        a = direct(p)
        if a:
            assert standard(a.n)
            if accepts(p, 2):
                assert a.x == red(p), (fmt(p), fmt(a.x), fmt(red(p)))
                b = solve(p)
                if b:
                    assert b == a, (fmt(a.n), fmt(b.n))
                t["same head"] += 1
        if i % 11 == 0 and len(p) <= 10:
            check(p, t, i % 3 == 0, False)
        if t["allowed"] % 2000 == 0:
            print(i, t, flush=True)
    print("links OK", t)


def main(full, random_only):
    boundaries()
    t = Counter()
    if not random_only:
        for n in range(2, 7 if full else 6):
            for i, p in enumerate(tables(2, n), 1):
                if i % 50000 == 0:
                    print(i, t, flush=True)
                try:
                    check(p, t, n < 6 or p[-1][1] > 2, n < 6 or p[-1][1] >= 4 and p[-2][1] == 4)
                except Exception:
                    print(fmt(p), t, flush=True)
                    raise
            print(n, t, flush=True)
    else:
        r = Random(20261231)
        for i in range(4500 if full else 200):
            p = randproj(r, r.randrange(7, 12), 1 + (i % 2))
            try:
                check(p, t, i % 3 == 0, i % 17 == 0)
            except Exception:
                print(i, fmt(p), t, flush=True)
                raise
            if (i + 1) % 500 == 0:
                print(i + 1, t, flush=True)
    print("OK", t)


def disabled(*args, **kwargs):
    return None


if __name__ == "__main__":
    import sys

    other = SimpleNamespace(
        accepts=disabled,
        solve=disabled,
        red=disabled,
        direct=disabled,
        evaluate=disabled,
        projection=disabled,
    )
    with patch.object(free_solver, "free_projective_terminal", other), patch.object(
        free_solver, "free_projective", other
    ), patch.object(free_projection, "free_projective", other):
        if "--links" in sys.argv:
            test_forest("--full" in sys.argv)
        else:
            main("--full" in sys.argv, "--random" in sys.argv)
