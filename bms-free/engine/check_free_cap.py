"""Check row merge simulations, paired streams, and periodic synthesis."""
from collections import Counter
from random import Random
from free_bms import *
from free_cap import *
from free_split import streams,project
from free_solver import normalize


def check(p,d,deep=True):
    d['input']+=1
    g=list(groups(p)) or [(0,)]
    a=merged(p)
    u=shadows(p)
    if u!=p:
        d['shadows']+=1
    for k in (0,1,3):
        q=expand(p,k)
        z=expand(a,k)
        assert len(q)==len(z)
        for c,e in zip(q,z):
            for r,ix in enumerate(g):
                vs=[c[i] for i in ix if c[i]]
                assert not vs or vs==[e[r]],(p,a,k,q,z,r,ix)
        if u!=p:
            assert shadows(q)==expand(u,k),(p,u,k,q,shadows(q),expand(u,k))
        d['pairs']+=1
    if (x:=shadow_stream(p)):
        for k in (0,1,4):
            assert shadows(expand(p,k))==expand(x,k),(p,x,k)
        d['period']+=1
    if len(p)<=5:
        for q,s,b in streams(p):
            for k in (0,1,4,7):
                word=expand(q,k)
                y=project(expand(p,k+6),s).result
                w=compact_rows(y)
                # If the cut inserts a new control row, compare the original
                # order after dropping every currently unused row.
                assert compact_rows(word)==compact_rows(y[:len(word)]),(p,q,s,b,k)
            d['split-stream']+=1
    if not deep:
        return
    v=normalize(p,budget=0)
    if v:
        if a!=p and (r:=normalize(a,budget=0)):
            assert v.answer<=tuple(c+(0,)*(len(p[0])-len(a[0])) for c in r.answer),(p,a,v,r)
            d['rank-bound']+=1
        if x:=diagonal_cap(p):
            assert v.answer==x,(p,x,v)
            d['rank-cap']+=1
        if (q:=shifted_head(p)) and (t:=normalize(q,budget=0)):
            assert v.answer==t.answer,(p,q,v,t)
            d['shifted']+=1


if __name__=='__main__':
    d=Counter()
    rng=Random(238057)
    for h,n in ((2,5),(3,4),(4,3)):
        for p in tables(h,n):
            check(p,d,n<=4)
        print(h,n,d,flush=True)
    for _ in range(8700):
        n=rng.randrange(3,10)
        h=rng.randrange(2,8)
        p=tuple(tuple(rng.randrange(i) if rng.randrange(3)==0 else 0 for r in range(h))
                for i in range(1,n+1))
        check(p,d,False)
    print("OK",d)
