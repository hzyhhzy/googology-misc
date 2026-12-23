"""Reproduce the reference, turn, and boundary tests for free_at_zeta."""

from sys import argv
from collections import Counter
from random import Random
from unittest.mock import patch

from free_decide import _single
from free_at_zeta import compare, normalize, projection, FIRST, LIMIT, LOW, EQ, HIGH
from free_bms import expand, turn, marked, tables, parse, fmt
from check_free_polynomial import earlier
from marked_fast import solve
import free_zeta as previous

SIX = frozenset(
    map(
        parse,
        [
            "00 00 12 33 22 31",
            "00 00 22 12 44 31",
            "00 00 22 13 30 41",
            "00 00 22 13 44 31",
            "00 00 22 30 13 41",
            "00 10 01 33 22 31",
            "00 10 01 33 22 51",
            "00 10 02 33 22 31",
            "00 10 12 33 22 31",
            "00 10 22 01 44 31",
            "00 10 22 02 44 31",
            "00 10 22 03 44 31",
            "00 10 22 12 44 31",
            "00 10 22 13 44 31",
            "00 11 02 33 20 31",
            "00 11 20 02 44 31",
        ],
    )
)


def special():
    assert len(SIX) == 16
    for p in SIX:
        # When the last column cuts at 1 in the high row, all finite
        # terms are bounded using only strict-subthreshold readers.
        assert p[-1][1] == 1
        assert previous.normalize(p) is None
        assert previous.normalize(p[:-1] + ((p[-1][0], 0),)) is not None
        assert normalize(p) == LIMIT
        for i in range(3):
            assert previous.normalize(expand(p, i)) is not None
    for s in ("00 11 21", "00 11 20 33 43", "00 10 22 31"):
        p = parse(s)
        assert normalize(p) == LIMIT
        assert normalize(p + ((0, 0),)) is None
        assert projection(p + ((0, 0),), {1}) == LIMIT


def references(full):
    S = Counter()

    def test(p, m, b, x):
        k = compare(p, m, b)
        j = (x > LIMIT) - (x < LIMIT)
        assert k == j, (fmt(p), m, b, fmt(x), k, j)
        S[k] += 1

    earlier(full, test)
    print(S, flush=True)


def random_trials(total):
    r = Random(917)
    S = Counter()
    for i in range(total):
        n = r.randrange(3, 10)
        p = [(0, 0)]
        for k in range(2, n + 1):
            p.append(
                (
                    r.choice([r.randrange(k), 0, 1, k - 1, r.randrange(k)]),
                    r.choice([0, 0, 1, r.randrange(k), r.randrange(k)]),
                )
            )
        p = tuple(p)
        m = (
            frozenset(
                j for j, (f, g) in enumerate(p, 1) if f == 0 and (i % 2 == 1 or r.randrange(2))
            )
            or FIRST
        )
        b = r.randrange(n) if i % 4 == 0 else 0
        try:
            z0 = compare(p, m, b)
            S[z0] += 1
            if z0 == EQ:
                S[(p[-1][1] == 1, "equal")] += 1
                if not p[-1][1] and any(p[-1]) and _single(p, m):
                    raise AssertionError("low equality")
            if marked(p):
                a = solve(p).answer
                assert normalize(p) == (a if a <= LIMIT else None), ("marked", fmt(a), normalize(p))
                S["marked"] += 1
            if any(p[-1]) and z0 != LOW:
                f, g = p[-1]
                q = turn(p)
                a = g or f
                marks = m | {j + n - a for j in m if a < j < n or j == a and not g}
                if n in m:
                    marks |= {len(q)}
                v = compare(q, marks, b)
                assert z0 == v, ("turn", z0, v, fmt(q), marks)
                S["turn"] += 1
                if z0 == EQ:
                    for c in (1, 2):
                        q = expand(p, c)
                        marks = m | {
                            j + l * (n - a)
                            for j in m
                            for l in range(1, c + 1)
                            if a < j < n or j == a and not g
                        }
                        if n in m:
                            marks |= {n + l * (n - a) for l in range(c)}
                        marks = frozenset(j for j in marks if j <= len(q) and not q[j - 1][0])
                        v = compare(q, marks, b)
                        assert v == (-1 if _single(p, m) else 0), (
                            "expansion",
                            z0,
                            v,
                            fmt(q),
                            marks,
                        )
                        S["exp"] += 1
        except Exception:
            print(i, fmt(p), m, b, S)
            raise
        if i % 4000 == 3999:
            print(i, S, flush=True)
    print("OK", S)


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
                m = frozenset(j for j, (f, g) in enumerate(p, 1) if f == 0)
                z0 = compare(p, m)
                S[z0] += 1
                if z0 == EQ:
                    assert p[-1][1], p
                    S[p[-1][1] == 1, "equal"] += 1
                if i % 50000 == 0:
                    print(i, S, flush=True)
                if z0 == LOW or z0 == HIGH and i % 23:
                    continue
                a = sol(p, budget=0)
                if a:
                    assert z0 == ((a.answer > LIMIT) - (a.answer < LIMIT)), (
                        fmt(p),
                        fmt(a.answer),
                        z0,
                        a.proof[:2],
                    )
                    S["cross" if z0 == 0 else "bigcross"] += 1
                elif z0 == EQ:
                    a = sol(p, budget=1)
                    if a:
                        assert a.answer == LIMIT, (fmt(p), fmt(a.answer))
                        S["one"] += 1
                    else:
                        S["new"] += 1
                        seen.add(p)
            except Exception:
                print(i, fmt(p), S)
                raise
        print(S)
    assert seen == SIX, (seen - SIX, SIX - seen)


if __name__ == "__main__":
    special()
    if "--width6" in argv:
        six()
    else:
        full = "--full" in argv
        references(full)
        random_trials(36000 if full else 500)
