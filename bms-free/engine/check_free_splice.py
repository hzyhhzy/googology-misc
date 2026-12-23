"""Check low splice formulas and clearing of top edges on all small tables."""
from collections import Counter
from functools import lru_cache
from random import Random
from free_splice import *
from free_solver import normalize
from free_bms import tables,control,expand,validate,fmt
from free_box import Box


@lru_cache(20000)
def read(p):
    t=normalize(p,budget=0)
    return t.answer if t else None


def check(p,d):
    d['inputs']+=1
    n=read(p)
    for v,r in routes(p,read):
        d[r.split('(')[0]]+=1
        if n:
            assert n==v,(p,n,v,r)
        else:
            n=v
    for j in screens(p):
        d['screens']+=1
        q=clear(p,j)
        validate(q)
        assert p[:j]==q[:j] and not any(0<v<=j for c in q[j:] for v in c)
        if n and (m:=read(q)):
            assert n==m,(p,j,q,n,m)
            d['comparisons']+=1
        if (x:=read(p[:j])) and (z:=state(p[:j],x,read)) and n and (y:=state(p,n,read)):
            assert z[1:]==y[1:],(p,j,z,y)
            d['states']+=1


if __name__=='__main__':
    rng=Random(1941)
    d=Counter()
    for h,n in [(1,6),(2,5),(3,4),(4,3)]:
        for p in tables(h,n):
            check(p,d)
        print(h,n,d,flush=True)
    for _ in range(3200):
        h=rng.randrange(2,5)
        n=rng.randrange(4,9)
        j=rng.randrange(1,n)
        a=tuple(tuple(rng.randrange(i) for r in range(h)) for i in range(1,j+1))
        b=tuple(tuple(rng.choice([0,1]*(r==0)+[0]+list(range(j+1,i)))
                      for r in range(h)) for i in range(j+1,n+1))
        check(a+b,d)
    print("OK",d)
