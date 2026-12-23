"""The penultimate shortcut simulation: both lifted certificates and actual ranks."""
from collections import Counter
from random import Random
from functools import lru_cache
from free_bms import tables,expand,control,fmt
from free_bounds import *
from free_solver import normalize


@lru_cache(12000)
def answer(p):
    t=normalize(p,budget=0)
    return t.answer if t else None


def match(p,q,d,deep):
    assert relaxation(p,q),(p,q)
    d['relations']+=1
    z=q
    h=len(p[0])
    if not p[-1][-1] and p[-1][-2]!=z[-1][-2]:
        s=p[-1][-2]
        if not s:
            z=z[:-1]+(p[-1],)
        else:
            while z[-1]!=p[-1]:
                assert control(z[-1])>=h-1 and z[-1][-2]>=s
                z=expand(z,1,limit=len(z))
                d['trims']+=1
    assert relaxation(p,z),(p,z,q)
    for k in range(3):
        a=expand(p,k)
        b=expand(z,k)
        assert not a or relaxation(a,b),(p,q,k,a,b)
        d['pairs']+=1
    if deep and (x:=answer(p)) and (y:=answer(q)):
        assert x<=y,(p,q,x,y)
        d['ranks']+=1


if __name__=='__main__':
    d=Counter()
    rng=Random(551934)
    for h,n in [(2,5),(3,4),(4,3)]:
        for q in tables(h,n):
            for p,i,a in shorten(q):
                match(p,q,d,True)
        print(h,n,d,flush=True)
    for j in range(10000):
        h=rng.randrange(2,8)
        n=rng.randrange(3,13)
        q=tuple(tuple(rng.randrange(i) for r in range(h-2))+
                (rng.randrange(1,i) if i>1 else 0,rng.randrange(i))
                for i in range(1,n+1))
        ok={a:safe(q,a) for a in range(1,n)}
        p=tuple(c[:-2]+(rng.choice([0]+[a for a in ok if c[-2] in ok[a]]),c[-1])
                for c in q)
        match(p,q,d,False)
    print("OK",d)
