"""Check address invariants, strict descendants, numerical bounds and limits."""
from collections import Counter
from random import Random
from functools import lru_cache
from free_bms import *
from free_proxy import *
from free_cap import chain
from free_solver import normalize
from parents import diagonal


@lru_cache(6000)
def old(p):
    r=normalize(p,budget=0)
    if r:
        return r.answer


def check(p,d,r,deep):
    d['inputs']+=1
    h=len(p[0])
    for s in [*cuts(p)]+([None] if len(list(cuts(p)))>1 else []):
        b=project(p,s)
        b.check()
        if s is None:
            assert len(b.q[0])==width(p)
            d['multiple']+=1
        if deep and (x:=old(p)) and (y:=old(b.q)):
            assert x<=tuple(c+(0,)*(h-len(c)) for c in y),(fmt(p),fmt(x),s,fmt(b.q),fmt(y))
            d['rank']+=1
        d['cases']+=1
        for k in (0,1,3):
            z=b.step(k)
            z.check()
            assert z.p==expand(p,k)
            d['terms']+=1
        for _ in range(35):
            if not b.p or len(b.q)>110:
                break
            while b.expose() is not b:
                b=b.expose()
                b.check()
                d['expose']+=1
            m=control(b.p[-1])
            if block(b.edges,m):
                d['high']+=1
            if m==1 and b.owner[b.p[-1][0]]:
                d['low-copy']+=1
            flat=[t for a in b.d for t in a]
            if len(set(flat))<len(flat):
                d['shared']+=1
            k=r.choice((0,0,1,1,2))
            b=b.step(k)
            b.check()
            d['sequence']+=1
    if chain(p) and width(expand(p,2))<=len(chain(p)):
        d['limit']+=1
        if deep and (x:=old(p)):
            w=len(chain(p))+1
            assert x==tuple(c+(0,)*(h-w) for c in diagonal(w,2)),(p,x)
            d['limit-rank']+=1


def random_case(r):
    h=r.randrange(3,8)
    s=r.randrange(2,h)
    n=r.randrange(3,10)
    used=[r.randrange(2) for _ in range(n)]
    return tuple((r.randrange(i),)+tuple(r.choice([0]+[a for a in range(1,i) if used[a]==(j>=s)])
                                     if r.randrange(4) else 0 for j in range(1,h))
                 for i in range(1,n+1))


if __name__=='__main__':
    r=Random(125333)
    d=Counter()
    for h,n in [(3,4),(4,3)]:
        for p in tables(h,n):
            check(p,d,r,True)
        print(h,n,d,flush=True)
    for _ in range(6000):
        check(random_case(r),d,r,False)
    print("OK",d)
