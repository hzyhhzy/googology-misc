"""Test the layered comparison against physical three-row expansion."""

from argparse import ArgumentParser
from collections import Counter
from random import Random
from free_bms import expand, fmt, turn
from free_jpacket import packet
from free_jlayers import (
    State,
    P,
    values,
    fixed,
    limit,
    actual,
    weight,
    status,
    normal,
    step,
    ONE,
    U,
    O,
    J,
    K,
    join,
    iterate,
    omega,
)


def generate(rng, levels, budget):
    p = []
    starts = []

    # Each call returns the range of columns in the final local program.
    def body(path, live):
        t = []
        g = []
        for i in range(rng.randint(0, 5)):
            pos = len(p) + 1
            op = rng.randrange(8)
            f = rng.choice([0] + t)
            if op <= 1 and live:
                b = rng.choice(live)
                c = (f, b, b)
            elif op <= 4:
                c = (f, rng.choice(path), 0)
            else:
                c = (f, rng.choice([0] + t), rng.choice([0] + g))
                g.append(pos)
            t.append(pos)
            p.append(c)
        return t

    def high(prev, s, path, live, levels):
        b = len(p) + 1
        starts.append(b)
        p.append((rng.choice([0] + prev), s, 0))
        pref = path + [b]
        if levels > 1 and len(starts) < budget and rng.random() < 0.77:
            for j in range(rng.randint(1, 3)):
                v = len(p) + 1
                starts.append(v)
                p.append((rng.choice([0] + prev) if j else b, b, b))
                prev = body(pref + [v], live + [b])
                for _ in range(rng.randint(0, 2)):
                    if len(starts) >= budget:
                        break
                    prev = high(prev, v, pref + [v], live + [b], levels - 1)
                if len(starts) >= budget:
                    break
        else:
            p.extend(((b, b, 0), (b + 1,) * 3))
            prev = body(pref, live + [b])
        for _ in range(rng.randint(0, 2)):
            if len(starts) >= budget:
                break
            prev = high(prev, b, pref, live, levels)
        return prev

    prev = []
    for _ in range(rng.randint(1, 3)):
        prev = high(prev, 0, [], [], levels)
        if len(starts) >= budget:
            break
    return State(tuple(p), tuple(starts))


def upper(d, full):
    rng = Random(23731)
    for i in range(3000 if full else 100):
        q = actual(rng.randint(1, 6), rng.randint(0, 5)) if i % 2 else generate(rng, 5, 10)
        for _ in range(60 if full else 15):
            op = q.op()
            if op == "base":
                assert q.p == step(ONE)
                d["base"] += 1
                break
            d[op] += 1
            if op in ("J", "H"):
                nodes = q.inspect()
                here = nodes[q.starts[-1]]
                b = q.p[-1][1]
                mode = status(nodes, here, b)
                if op == "J" and b != here.b:
                    mode = "outer"
                if op == "H" and nodes[b].form == "K":
                    mode = "K"
                d[op + "-" + mode] += 1
            k = rng.randrange(3) if len(q.p) < 70 and len(q.starts) < 18 else 0
            try:
                new = q.check_move(k)
                if op == "turn":
                    assert new.p == turn(q.p)
                elif op.startswith("pop"):
                    assert new.p == q.p
                else:
                    assert expand(q.p, k) == new.p
            except Exception:
                print(fmt(q.p), q.starts, op, k)
                raise
            q = new
        if (i + 1) % 400 == 0:
            print(i + 1, d, flush=True)
    assert all(d[x] for x in ("J-outer", "H-past", "H-K", "pop-S", "turn"))
    print("forest OK", d, flush=True)


def fixed_step(a, k):
    """One step in the proof that F(x) is fixed by continuous epsilon iteration."""
    d = join(a, tuple((j, j, 0) for j in range(1, k + 1)))
    t = d + ((len(a) + 1, 1, 0),)
    copy = expand(t, 1)
    q = packet((O, (1, 1, 0)), d, 2)
    longer = d + ((len(d), len(d), 0),)
    assert iterate(ONE, normal(d)) <= normal(q) <= normal(copy) < normal(t) <= normal(longer)


def algebra(d, full):
    from free_jlayers import solve

    for r in range(7 if full else 2):
        for p in (P, expand(P, r + 1)):
            expected = limit() if p == P else values(r).y
            for _ in range(5):
                assert solve(p) == expected
                p = turn(p)
                d["forms"] += 1
        for a in (values(r).start, values(r).z):
            for k in range(1, 5 if full else 3):
                fixed_step(a, k)
                d["fixed steps"] += 1
    q = limit()
    assert iterate(ONE, q) == q and fmt(q) == "000 111 110 333 300 300"
    prev = ONE
    for i in range(16 if full else 3):
        a, r, z, y = values(i)
        assert a < r < z < y < q
        assert r == omega(prev)
        assert fixed(i)
        assert z == normal(weight("J", i))
        assert z < normal(weight("S", i)) < y
        assert expand(P, i + 1) == expand(P, i) + ((0, 2 * i + 2, 0), (2 * i + 3,) * 3)
        for e in range(6 if full else 2):
            old = weight("past", i, e)
            src = weight("past", i, e - 1) if e > 0 else weight("S", i - 1) if i > 0 else ONE
            assert normal(step(src)) < normal(old) < r
            d["caps"] += 1
        prev = r
    print("arithmetic OK", d, flush=True)


def lower(d, full, lean):
    import json
    from pathlib import Path
    import sys
    from free_jlayers import (
        tag,
        root,
        anchor,
        decode,
        concrete,
        program,
        simple,
        primary,
        boost,
        expose,
        fresh,
        logical_expand,
    )

    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    import build

    batch = []

    def drain():
        if batch:
            lines = build.run("ReturnProbe", "".join(json.dumps(w.wire()) + "\n" for w in batch))
            for v, w in zip(lines, batch, strict=True):
                assert json.loads(v) is True, w
                d["lean"] += 1
            batch.clear()
            print("checked", d["lean"], flush=True)

    def note(w):
        d["map"] += 1
        if lean:
            batch.append(w)
            if len(batch) >= 1800:
                drain()

    rng = Random(349821)
    for L in range(10 if full else 3):
        for k in range(7):
            note(primary(L + 1, k))
            a = program(simple(L, k), L)
            if k:
                assert a == expand(step(weight("J", L)), k - 1)
            assert normal(a) < values(L).y
            d["primary"] += 1
    for r in range(960 if full else 80):
        L = rng.randrange(5)
        t = [tag(L)]
        targets = [0]
        for j in range(1, rng.randrange(2, 11)):
            f = rng.randint(1, j)
            typ = rng.randrange(9)
            i = rng.randint(0, L)
            if typ == 0:
                c = tag(L)
            elif typ == 1:
                c = tag(i, f)
            elif typ == 2:
                c = (f, anchor(i), 0)
            elif typ <= 5:
                c = (f, root(i), 0)
            else:
                c = (f, rng.randint(0, j), rng.choice(targets))
                targets.append(j + 1)
            t.append(c)
        t = tuple(t)
        v = program(t, L)
        for hist in ((0,) * (L + 1), tuple(rng.randrange(4) for _ in range(L + 1))):
            f, g, h = t[-1]
            k = rng.randint(1, 3)
            if g >= 0:
                u = logical_expand(t, k)
                assert program(u, L) == expand(v, k)
                assert concrete(hist, u) == expand(concrete(hist, t), k)
                if u.count(tag(L)) > 1:
                    d["extra-low-zero"] += 1
                for w in fresh(hist, t, k):
                    note(w)
                d["ordinary-lower"] += 1
            elif not f:
                assert t[-1] == tag(L)
                assert v == packet(program(t[:-1], L), weight("J", L), 0)
                d["zero-lower"] += 1
            elif h or g == anchor(decode(g)):
                u, w = expose(hist, t)
                note(w)
                if not h:
                    u, w = expose(hist, u)
                    note(w)
                assert v == program(u, L)
                d["J-lower" if h else "P-lower"] += 1
            else:
                for w in boost(hist, t, k):
                    note(w)
                d["H-lower"] += 1
                if decode(g) < L:
                    d["early-H"] += 1
    drain()
    print("lower OK", d, flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--lean", action="store_true")
    cli.add_argument("--only", choices=("upper", "lower"))
    args = cli.parse_args()
    d = Counter()
    if args.only != "lower":
        algebra(d, args.full)
        upper(d, args.full)
    if args.only != "upper":
        lower(d, args.full, args.lean)
