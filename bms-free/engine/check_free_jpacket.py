"""Structural checks for free_jpacket. No rank equality inferred from samples."""

from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys

from free_bms import expand, fmt, tables
from free_epsilon import iterate
from free_jpacket import (
    B,
    J,
    K,
    ONE,
    advance,
    base,
    bound,
    chain,
    child,
    first,
    join,
    packet,
    step,
    translate,
    valid,
    witness,
)
from free_triple import box2, turn_at

sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
import build


def random_program(rng, n):
    t = []
    seen = []
    for i in range(2, n + 2):
        ids = [0] + list(range(2, i))
        if rng.randrange(3) == 0:
            t.append((rng.choice(ids), 1, 1))
            seen.append(i)
        else:
            t.append(
                (rng.choice(ids), rng.choice(ids), rng.choice([a for a in ids if a not in seen]))
            )
    return tuple(t)


def programs(full):
    for n in range(1, 4 if full else 3):
        for t in tables(3, n + 1, ONE):
            if valid(t[1:]):
                yield t[1:]
    rng = Random(7311)
    for _ in range(2500 if full else 110):
        yield random_program(rng, rng.randint(1, 12))


def check(full=False, lean=False):
    r, z = bound()
    assert fmt(r) == "000 111 110 333 300"
    assert fmt(z) == "000 111 110 333 300 110 666"
    assert iterate(ONE, z) == iterate(r, z) == z
    assert not valid((J, (0, 0, 2)))
    assert not valid(((0, 1, 0),))
    assert not valid(((1, 1, 1),))
    assert not valid(((0, 0, 1),))
    d = Counter()
    batch = []

    def note(w):
        d["map"] += 1
        if any(w.cert.blocks()):
            d["block"] += 1
        if lean:
            batch.append(w)
            if len(batch) >= 1000:
                flush()

    def flush():
        if batch:
            wire = "".join(json.dumps(w.wire()) + "\n" for w in batch)
            result = build.run("ReturnProbe", wire)
            for w, line in zip(batch, result, strict=True):
                assert json.loads(line) is True, w
                d["lean"] += 1
            batch.clear()
            print(d, flush=True)

    for k in range(18 if full else 4):
        w = first(k)
        note(w)
        t = (J,) + tuple((i + 1, i + 1, 0) for i in range(1, k + 1))
        assert translate(t, r) == join(r, chain(k))
        assert expand(step(r), k) == join(r, chain(k + 1))
        assert expand(B, k) == join(ONE + (K, (0, 2, 0)), chain(k), 3)
        assert w.target == turn_at(box2(expand(B, k), 2, 2), 2)
        d["B"] += 1
    a0 = step(ONE)
    seeds = [ONE, a0, step(a0), step(step(a0))]
    for t in programs(full):
        d["programs"] += 1
        assert valid(t)
        lifted = translate(t, r)
        if t[-1][2] != 1:
            for k in range(4):
                q = child(t, k)
                assert expand(lifted, k) == translate(q, r)
                for a, priv in [(a0, False), (seeds[k], True)]:
                    assert expand(base(a, t, priv), k) == base(a, q, priv)
                d["term"] += 1
        elif not t[-1][0]:
            assert lifted == packet(translate(t[:-1], r), r, 0)
            d["null"] += 1
        else:
            d["active"] += 1
            for m in range(4 if full else 2):
                a = seeds[m]
                for priv in (False, True):
                    init = a if priv else a0
                    q = init
                    for _ in range(m):
                        q = step(q)
                    nxt = advance(t, q)
                    assert translate(nxt, r) == packet(translate(t[:-1], r), q, lifted[-len(r)][0])
                    for cert in witness(t, init, priv, m):
                        note(cert)
                    assert cert.source == base(q, nxt, True)
                    d["series"] += 1
    flush()
    print("OK", d)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--lean", action="store_true")
    args = cli.parse_args()
    check(args.full, args.lean)
