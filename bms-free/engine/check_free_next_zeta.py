"""Check two-row readings below zeta_omega and both kinds of subscript."""

from collections import Counter
from random import Random
from sys import argv
from unittest.mock import patch

from check_free_charges import random_trials
from check_free_polynomial import earlier
from check_free_zeta import levels
from free_bms import fmt, parse, expand, tables
from free_blocks import series
from free_finite import FIRST
import free_at_zeta as previous
import free_next_zeta as reader
from free_next_zeta import active, root, normalize, projection, encode, FIXED, LIMIT
from free_nested_index import epsilon, strict, left_difference, zlevel, zeta, ZetaIndex
from free_omega_towers import ONE, OMEGA, add, lead, omega, sup, approach, evaluate, show
from parents import standard


def special():
    assert normalize(LIMIT) is None
    for j in range(7):
        Z = zeta(j)
        assert epsilon(Z) == Z and strict(Z) == add(Z, ONE)
        assert encode(Z) == expand(LIMIT, j)
        for x in (Z, epsilon(add(Z, ONE)), epsilon(add(Z, OMEGA)), omega(add(Z, OMEGA))):
            a = encode(x)
            assert standard(a) and a < LIMIT and normalize(a) == a, (show(x), a)
            for t in range(1, 7):
                y = approach(x, t)
                assert y < x and sup(y, t) == x, (show(x), show(y), show(sup(y, t)))
                d = {i: 4 + i for i in range(1, t + 1)}
                assert evaluate(y, d) < evaluate(x, d)
                x = y
    for p in (parse("00 11 22"), parse("00 11 21 30")):
        assert normalize(p) is None


def references(full):
    S = Counter()

    def test(p, m, b, x):
        v = projection(p, m, b)
        assert v == (x if x < LIMIT else None), (fmt(p), m, b, fmt(x), fmt(v) if v else v)
        S["<Z" if x < FIXED else "=Z" if x == FIXED else "<Zomega" if v else ">=Zomega"] += 1

    earlier(full, test)
    print(S, flush=True)


def ln(x):
    return zlevel(x)


def on(x):
    if x and x == lead(x) and isinstance(x[0][0].index, ZetaIndex) and x[0][0].kind == 1:
        return x[0][0].index.i
    return zlevel(x)


def profiles(total):
    r = Random(711068)
    bases = [ONE, add(OMEGA, ONE), add(epsilon(), ONE)]
    for i in range(5):
        a = zeta(i)
        bases += [add(a, ONE), add(epsilon(add(a, ONE)), ONE)]
    S = Counter()

    def profile(a):
        if any(x is None for x in a):
            assert all(x is None for x in a), "top"
            S["all-top"] += 1
            return
        if a[0] == a[-1]:
            S["same"] += 1
            return
        assert all(x >= u for x, u in zip(a, bases)), "bound"
        for fn in (ln, on):
            b = [fn(x) for x in a]
            if b[0] == b[-1]:
                continue
            d = b[-1] - ln(bases[-1])
            assert 0 <= d <= b[0] and all(t == max(b[0], ln(u) + d) for t, u in zip(b, bases)), (
                fn.__name__,
                b,
                d,
            )
            S[fn.__name__, d] += 1
        for fn in (strict, levels):
            b = [fn(x) for x in a]
            if all(x >= u for x, u in zip(b, bases)):
                S["strong"] += 1
                continue
            if b[0] == b[-1]:
                continue
            d = left_difference(strict(bases[-1]), b[-1])
            assert d <= b[0] and all(t == max(b[0], add(strict(u), d)) for t, u in zip(b, bases)), (
                fn.__name__,
                list(map(show, b)),
                show(d),
            )
            S["weak"] += 1

    for i in range(total):
        n = r.randrange(4, 10)
        p = [(0, 0)]
        for k in range(2, n + 1):
            p.append(
                (
                    r.choice([r.randrange(k), 0, 1, k - 1, r.randrange(k)]),
                    r.choice([0, 0, 1, r.randrange(k), r.randrange(k)]),
                )
            )
        if i % 3:
            p[1] = (1, 1)
            p[2] = (2, 1)
        a = r.randrange(2, n + 1)
        if i % 2:
            a = n
        p[a - 1] = (r.choice([r.randrange(a), 0, a - 1, 1]), 0)
        for j in range(a, n):
            p[j] = tuple(0 if t == a else t for t in p[j])
        p = tuple(p)
        m = (
            frozenset(
                j for j, (f, g) in enumerate(p, 1) if f == 0 and (i % 2 == 1 or r.randrange(2))
            )
            or FIRST
        )
        b = r.randrange(n) if i % 4 == 0 else 0
        W = [(ONE,) * (a - 1) + (x,) + (ONE,) * (n - a) for x in bases]
        try:
            A = [series(p, w, m, active, 1, b) for w in W]
            profile(A)
            if i % 3 == 0:
                L = [root(p, w) for w in W]
                A = [v.value if v else None for v in L]
                profile(A)
                if L[0]:
                    assert all((v.shift is None) == (L[0].shift is None) for v in L)
                    if L[0].shift is not None and L[0].shift != L[-1].shift:
                        A = [v.shift for v in L]
                        assert all(x >= y for x, y in zip(A, bases)), "shift"
                        b0 = ln(A[0])
                        d = ln(A[-1]) - ln(bases[-1])
                        if ln(A[-1]) > b0:
                            assert d <= b0 and all(
                                ln(x) == max(b0, ln(y) + d) for x, y in zip(A, bases)
                            )
        except Exception:
            print(i, fmt(p), m, b, "weight", a, S, flush=True)
            print([show(x) if x is not None else "Top" for x in A], flush=True)
            raise
        if i % 5000 == 4999:
            print(i, S, flush=True)
    print("done", S)


def six():
    import free_solver, free_projection

    sol = free_solver.normalize
    seen = set()
    with patch.object(free_solver, "free_cutoff", previous), patch.object(
        free_projection, "free_cutoff", previous
    ):
        S = Counter()
        for i, p in enumerate(tables(2, 6)):
            try:
                v = normalize(p)
                if i % 50000 == 0:
                    print(i, S, flush=True)
                if v is not None and v <= FIXED:
                    S["old"] += 1
                    continue
                if v is None:
                    S["large"] += 1
                    if i % 23:
                        continue
                else:
                    assert v < LIMIT and standard(v)
                    S["middle"] += 1
                a = sol(p, budget=0)
                if a:
                    assert v == (a.answer if a.answer < LIMIT else None), (
                        fmt(p),
                        fmt(a.answer),
                        v,
                        a.proof[:2],
                    )
                    S["cross" if v is not None else "bigcross"] += 1
                elif v is not None:
                    a = sol(p, budget=1)
                    if a:
                        assert a.answer == v, (fmt(p), fmt(a.answer))
                        S["one"] += 1
                    else:
                        S["new"] += 1
                        seen.add(p)
            except Exception:
                print(i, fmt(p), S)
                raise
        print(S, flush=True)
    assert not seen, sorted(map(fmt, seen))[:50]
    assert (S["old"], S["middle"], S["large"]) == (286214, 9085, 223101)


if __name__ == "__main__":
    special()
    if "--width6" in argv:
        six()
    else:
        full = "--full" in argv
        references(full)
        profiles(40000 if full else 250)
        random_trials(
            60000 if full else 300,
            reader=reader,
            previous=previous,
            cap=LIMIT,
            seed=135695,
            earlier_limit=FIXED + ((0, 0),),
        )
