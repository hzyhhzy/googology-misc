"""Check the final high cut over unit programs at several concrete bases."""

from collections import Counter
import sys
from random import Random
from unittest.mock import patch

from arithmetic import next_epsilon, times
from parents import standard, diagonal
from free_bms import tables, parse, fmt, expand, validate
from free_fan import o
from free_port_limit import BASE, analyze, index, projected, solve
from free_port_marks import program, evaluate, red
from free_port_word import opened
from free_open_high import specialize, lift
from free_solver import normalize, simple_red, read_prefix
from free_period_tail import shorten


def check(p, stats, deep=True):
    f, u = p[-1]
    if not f >= u > 2 or p[u - 1][1] > 1:
        return
    root = None
    for s in range(2, u):
        if max(p[s - 1]) > 1:
            continue
        if not (v := analyze(p, s)):
            continue
        stats["trials"] += 1
        if not (i := index(p, s)):
            continue
        old = read_prefix(p[: s - 1])
        if not old or not old[1]:
            continue
        n, x = old
        y = projected(i.marked, x)
        assert standard(y)
        if root:
            assert root == y, (p, root, y)
        root = y
        stats["red"] += 1
        stats["large"] += v.large
        stats["upper-different"] += i.marked != i.whole
        stats["nonprincipal"] += len(i.marked) > 1
        stats["prefix"] += s > 2
        stats["indirect"] += f > u
        stats["nested"] += any(t.body for t in v.units)
        stats["double"] += any(t.high == t.low == s for t in v.units)
        a = solve(p, read_prefix)
        if a:
            assert a == (times(n, y), y) and standard(a[0]), (p, a, y)
            stats["solved"] += 1
        if not deep:
            continue
        if b := normalize(p, budget=0):
            assert not a or b.answer == a[0], (fmt(p), fmt(b.answer), fmt(a[0]), b.proof)
            assert y <= b.answer
            stats["rank-check"] += int(bool(a))
            if r := simple_red(p, b.answer):
                assert r == y, (p, y, r)
                stats["red-check"] += 1
        if a and (q := shorten(p)) and (b := normalize(q, budget=0)):
            assert a[0] == b.answer, (p, q, a, b)
            stats["alternate"] += 1
        for d in (BASE, next_epsilon(BASE), diagonal(2, 3)):
            c = v.opened(p, d)
            w = v.opened(p, d, True)
            assert c <= w
            for val, h in ((i.marked, c), (i.whole, w)):
                e = o.read_standard(d)
                assert specialize(val, e) == o.read_standard(h)
                assert lift(o.read_standard(h), e) == val
                stats["base"] += 1
            lc = lw = ()
            for k in (0, 1, 2):
                q = expand(p, k)
                t = program(q, s)
                assert t is not None
                z = evaluate(q, s, d)
                part = z.both if q[s - 1][0] else z.mark
                total = opened(t, s, d, cold=not p[s - 1][1])
                assert lc <= part < c and lw < total < w, (
                    fmt(p),
                    s,
                    k,
                    fmt(part),
                    fmt(c),
                    fmt(total),
                    fmt(w),
                )
                lc, lw = part, total
                stats["opened"] += 1
                if d != BASE:
                    continue
                assert red(q, s, x) < y, (p, q, x, y)
                stats["prefix-colour"] += 1
                if a and len(q) <= 12 and (m := normalize(q, budget=0)):
                    assert m.answer < a[0], (p, q, m, a)
                    stats["term"] += 1


def make(r):
    s = r.randrange(2, 5)
    p = [(r.randrange(i), r.randrange(min(3, i))) for i in range(1, s)]
    p.append((r.randrange(2), 1))
    units = [0, 1, s]

    def add():
        j = len(p) + 1
        z = r.randrange(5)
        if z == 0:
            p.append((s, s))
        elif z < 3:
            p.append((r.randrange(2), s))
            for _ in range(r.randrange(1, 3)):
                p.append((r.randrange(j, len(p) + 1), r.choice([j, 0, 1])))
        else:
            p.append((r.choice(units), r.randrange(2)))
        units.append(j)

    for _ in range(r.randrange(3)):
        add()
    u = len(p) + 1
    p.append((r.choice(units + [s, 1]), r.randrange(2)))
    units.append(u)
    for _ in range(r.randrange(1, 4)):
        add()
    f = u
    for _ in range(r.randrange(3)):
        p.append((f, r.randrange(2)))
        f = len(p)
    p.append((f, u))
    validate(tuple(p))
    return tuple(p)


def main(full):
    stats = Counter()
    for n in range(4, 7 if full else 6):
        j = 0
        for p in tables(2, n):
            a, u = p[-1]
            if not a >= u > 2 or p[u - 1][1] > 1:
                continue
            j += 1
            check(p, stats, n <= 5 or j % 11 == 0 or any(g > 2 for f, g in p[:-1]))
        print(n, stats, flush=True)
    for p in (
        "00 11 20 12 44 33",
        "00 11 21 12 44 33",
        "00 01 22 10 21 44",
        "00 11 22 11 02 44",
        "00 11 21 02 44 33",
    ):
        check(parse(p), stats)
    r = Random(4218)
    for i in range(1600 if full else 100):
        p = make(r)
        check(p, stats, i % 4 == 0 and len(p) <= 11)
        stats["random"] += 1
        if i % 400 == 399:
            print(i + 1, stats, flush=True)
    print("OK", stats)


if __name__ == "__main__":
    with patch("free_port_limit.solve", new=lambda *args: None):
        main("--full" in sys.argv)
