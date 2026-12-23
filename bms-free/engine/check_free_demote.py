"""Check the simultaneous comparison, including seams of higher tables."""

from __future__ import annotations
from collections import Counter
from random import Random
from sys import argv
from itertools import combinations, product

from free_bms import expand, control, tables
from free_bounds import safe, relaxation
from free_demote import certified, choices, least
from free_solver import normalize


def related(p, q):
    if len(p) != len(q) or any(c[:-2] != d[:-2] for c, d in zip(p, q)):
        return False
    flags = frozenset(i for i, (c, d) in enumerate(zip(p, q), 1) if c[-1] != d[-1])
    if any(c[-1] in flags and j not in flags for j, c in enumerate(p, 1)):
        return False
    for j, (c, d) in enumerate(zip(p, q), 1):
        a = c[-2]
        if j not in flags:
            if a and d[-2] != a and d[-2] not in safe(q, a):
                return False
            continue
        if d[-1] or not c[-1] or d[-2] != c[-1]:
            return False
        if a:
            targets = safe(q, a)
            while j in flags:
                j = p[j - 1][-1]
                if j <= a or j not in targets:
                    return False
    return True


def children(p, q):
    if not p[-1][-1] and p[-1][-2] != q[-1][-2]:
        q = q[:-1] + (p[-1],)
        assert related(p, q)
    if not control(p[-1]):
        yield p[:-1], q[:-1]
    else:
        for i in (0, 1, 2):
            yield expand(p, i), expand(q, i)


def verify(p, q, steps, counts):
    assert related(p, q), (p, q)
    if not steps or not p:
        return
    for a, b in children(p, q):
        counts["child"] += 1
        verify(a, b, steps - 1, counts)


def check(p, counts, all_sets=False, read=True):
    opts = dict(choices(p, exhaustive=all_sets))
    if all_sets:
        ids = [i for i, c in enumerate(p, 1) if c[-1]]
        exact = {
            u for n in range(1, len(ids) + 1) for js in combinations(ids, n) if (u := least(p, js))
        }
        assert set(opts) == exact, (p, opts, exact)
        if len(p) <= 4:
            # Directly enumerate every assignment of penultimate parents.
            for n in range(1, len(ids) + 1):
                for js in combinations(ids, n):
                    best = least(p, js)
                    for parents in product(
                        *(range(i) if i not in js else (c[-1],) for i, c in enumerate(p, 1))
                    ):
                        q = tuple(
                            c[:-2] + (a, 0 if i in js else c[-1])
                            for i, (a, c) in enumerate(zip(parents, p), 1)
                        )
                        if related(p, q):
                            assert best and relaxation(best, q), (p, q, best)
                            counts["minimal"] += 1
    if not opts:
        return
    counts["applicable"] += 1
    a = normalize(p, budget=0) if read else None
    for q, flags in opts.items():
        counts["certificates"] += 1
        old = certified(p, flags)
        if old:
            assert old == q
        else:
            counts["adjusted"] += 1
        if any(p[i - 1][-2] for i in flags):
            counts["positive"] += 1
        verify(p, q, 2, counts)
        if a and (b := normalize(q, budget=0)):
            assert a.answer <= b.answer, (p, q, a, b)
            counts["compared"] += 1
            counts["equal"] += a.answer == b.answer


def randoms(total):
    rng = Random(271180)
    for _ in range(total):
        h = rng.randrange(2, 7)
        p = [(0,) * h]
        for j in range(2, rng.randrange(4, 12)):
            c = tuple(rng.choice([0, rng.randrange(j), rng.randrange(j)]) for _ in range(h))
            p.append(c)
        yield tuple(p)


if __name__ == "__main__":
    full = "--full" in argv
    groups = [(2, 4), (3, 3), (4, 3)]
    if full:
        groups.extend([(2, 5), (3, 4), (5, 3)])
    for h, n in groups:
        S = Counter()
        for p in tables(h, n):
            check(p, S, True)
        print(h, n, S, flush=True)
    S = Counter()
    for p in randoms(25000 if full else 600):
        check(p, S, False, False)
    print("random", S, flush=True)
