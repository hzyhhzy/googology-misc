"""Check two word algorithms, marked root counts, and actual expansions."""
from __future__ import annotations
from collections import Counter
from random import Random
from free_bms import *
from free_local import solve
from free_star import solve as small
from free_scan import normalize as scan
from parents import standard
from marked_fast import solve as verified_case


def check(p,d):
    d['inputs']+=1
    x=small(p)
    v=solve(p)
    if x:
        assert x==v,(p,x,v)
        d['star']+=1
    if not v:
        return
    n,r=v
    d['ok']+=1
    assert standard(n) and standard(r) and r<=n,(p,v)
    if marked(p):
        assert verified_case(p).answer==n,(p,v)
        if len(p[0])==2:
            from segments import colour_two
            assert colour_two(p).counts[-1]==r,(p,v)
        d['marked']+=1
    elif (a:=scan(p)):
        assert a==n,(p,a,v)
        d['scan']+=1
    if not any(c[0]==1 for c in p):
        assert r==p[:1],(p,v)
    if all(c[0] for c in p[1:]):
        assert n==r,(p,v)
    t=control(p[-1])
    if t:
        for q in (restart(p),turn(p)):
            if (b:=solve(q)):
                # Recolouring a turned copy of column one as a new
                # physical root may lose red occurrences in the low case.
                assert b.rank==n,(p,q,b,v)
                if t>1 or p[-1][0]!=1:
                    assert b.red==r,(p,q,b,v)
                d['turn']+=1
        last=()
        for j in (0,1,2):
            if (b:=solve(expand(p,j))):
                assert last<b.rank<n,(p,j,b,n)
                last=b.rank
                d['term']+=1


if __name__=='__main__':
    d=Counter()
    for h,n in [(2,5),(3,4),(4,3)]:
        for p in tables(h,n):
            check(p,d)
    rng=Random(1787)
    for _ in range(2000):
        h,n=rng.randrange(2,5),rng.randrange(2,9)
        p=[]
        for i in range(n):
            t=rng.randrange(1,h+1)
            c=[0]*h
            c[t-1]=rng.randrange(i+1)
            if t>=2 and rng.randrange(2):
                c[0]=rng.choice([c[t-1],rng.randrange(i+1)])
            p.append(tuple(c))
        check(tuple(p),d)
    print('OK',d)
