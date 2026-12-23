"""Cross-check the terminal return bound with other proved rules."""

from collections import Counter
from random import Random
from unittest.mock import patch
from argparse import ArgumentParser

from free_bms import parse, fmt, tables, expand
from free_solver import normalize, simple_red
from free_projective_terminal import solve
from parents import standard


def check(p, t, terms=False):
    a = solve(p)
    if not a:
        return
    assert standard(a)
    t["solved"] += 1
    b = normalize(p, budget=0)
    if b:
        assert b.answer == a, (fmt(p), fmt(a), fmt(b.answer), b.proof)
        t["rank"] += 1
        m = simple_red(p, a)
        if m:
            assert a == m, (fmt(p), fmt(a), fmt(m))
            t["red"] += 1
    if terms:
        for k in range(3):
            v = normalize(expand(p, k), budget=0)
            if v:
                assert v.answer < a, (fmt(p), k, fmt(a), fmt(v.answer))
                t["terms"] += 1


def program(r, n):
    path = [2]
    p = ((0, 0), (r.randrange(2), 0))
    for j in range(3, n):
        if j == 3 or r.random() < 0.56:
            if len(path) > 1 and r.random() < 0.16:
                path = path[: r.randrange(1, len(path))]
            g = path[-1]
            f = r.choice([0, 1] + path + [g])
            path.append(j)
        else:
            g = r.choice([0] + path)
            f = r.choice([0, 1] + path)
        p += ((f, g),)
    return p + ((r.choice(path[1:]), 1),)


def main(full):
    for s, z in [
        ("00 00 12 20 33 31", "00 11 22 21"),
        ("00 10 02 20 33 51", "00 11 22 31"),
        ("00 00 22 13 34 31", "00 11 22 30 21"),
    ]:
        assert solve(parse(s)) == parse(z)
    t = Counter()
    for n in range(4, 7 if full else 6):
        for p in tables(2, n):
            if p[-1][1] == 1 and p[-1][0] > 2 and not any(g == 1 for a, g in p[:-1]):
                check(p, t, n <= 5 or p[-2][1] >= 3)
        print(n, t, flush=True)
    r = Random(20261230)
    t = Counter()
    for i in range(5200 if full else 150):
        p = program(r, r.randrange(7, 11))
        check(p, t, i % 13 == 0)
        if (i + 1) % 1000 == 0:
            print(i + 1, t, flush=True)
    print("random OK", t)


if __name__ == "__main__":
    import free_solver
    from types import SimpleNamespace

    cli = ArgumentParser()
    cli.add_argument("--full", action="store_true")
    with patch.object(
        free_solver, "free_projective_terminal", SimpleNamespace(solve=lambda *a, **kw: None)
    ):
        main(cli.parse_args().full)
