"""Compare unrestricted addresses with Lean's BM.Table primitives."""
from free_bms import *
from random import Random
from pathlib import Path
import json
import sys
import parents
sys.path.insert(0,str(Path(__file__).with_name("free-lean")))
import build


def cases():
    rng = Random(66439)
    for h,n in [(1,6),(2,4),(2,5),(3,3),(3,4),(4,3),(5,3)]:
        count = 0
        for p in tables(h,n):
            yield p,rng.randint(0,4)
            count += 1
        assert count == factorial(n)**h
    for _ in range(600):
        h,n = rng.randint(1,10),rng.randint(2,16)
        yield tuple(tuple(rng.randrange(i) for r in range(h)) for i in range(1,n+1)),rng.randint(1,6)
    for s in ["000 000 102", "000 100 102", "00 10 02", "00 01 21"]:
        for k in range(5):
            yield parse(s),k


def item(p,k):
    validate(p)
    q = expand(p,k)
    assert validate(q) >= 0 and q < p
    assert q[:len(p)] == expand(p,k,limit=len(p))
    assert expand(p,k+1)[:len(q)] == q
    if marked(p):
        assert q == parents.expand(p,k)
    t,r,s = (),(),0
    if control(p[-1]):
        t,r = turn(p),restart(p)
        s = control(r[-1])
        assert expand(r,k) == expand(t,k) == expand(p,k+1)
    return [p,[k,s]],[marked(p),[p,q,t,r]]


def check():
    counts = [0,0]
    payload,expected = [],[]
    def flush():
        answers = build.run("Probe", "".join(payload))
        if len(answers) != len(expected):
            raise ValueError("Lean output length mismatch")
        for raw,ans,goal in zip(payload,answers,expected,strict=True):
            if json.loads(ans) != goal:
                raise ValueError((raw,ans,goal))
        payload.clear()
        expected.clear()
    for p,k in cases():
        args,goal = item(p,k)
        counts[int(goal[0])] += 1
        payload.append(json.dumps(args)+"\n")
        expected.append(json.loads(json.dumps(goal)))
        if len(payload) >= 50000:
            flush()
    if payload:
        flush()
    print("Lean agrees on input, ancestry, expansion, turn and restart.",
          counts[0],"unmarked,",counts[1],"marked,",sum(counts),"total.")


if __name__ == '__main__':
    check()
