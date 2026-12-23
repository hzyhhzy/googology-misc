"""Verify the middle-row invariant and both actual expansion embeddings."""
from itertools import product
from collections import Counter
from random import Random
import free_endpoint as F
from free_endpoint import *
from free_bms import tables
from free_overlap import choices as old_choices
from free_split import cuts
from check_free_split import check_image,answer
from check_free_overlap import gen


def check(p,d,deep):
    d['inputs']+=1
    for s in range(2,len(p[0])):
        u=least(p,s)
        if deep:
            choices_all=[frozenset(i+1 for i in range(len(p)) if (m>>i)&1)
                         for m in range(2**(len(p)-1))]
            good=[v for v in choices_all if valid(p,s,v)]
            assert (u is None and not good or
                    u in good and all(u<=v for v in good))
        if u is None or not any(c[s-1] in u for c in p):continue
        rep=project(p,s,u)
        validate(rep.result)
        m=control(p[-1])
        low=not m or p[-1][m-1] not in u
        for k in range(4):
            check_image(p,rep,lambda j:term(p,s,u,j),k,d,low)
        d['cuts']+=1
        if any(c[s-1] in u and a for c,a in zip(p,ends(p,s,u)[1:])):
            d['nonzero endpoint']+=1
        if not list(old_choices(p)) and not list(cuts(p)):
            d['new']+=1
        if deep and (a:=answer(p)) and (b:=answer(rep.result)):
            assert a==tuple(c+(0,)*(len(p[0])-len(c)) for c in b),(p,s,u,rep,a,b)
            d['matched']+=1


def family(r):
    p=[(0,0,0)]
    lo=[0]
    hi=[1]
    for i in range(2,r.randrange(5,16)):
        f=r.choice(lo)
        if r.randrange(2):
            t=r.choice(hi)
            g=t
            if r.randrange(4)==0:g=p[t-1][1]
            h=t
        else:
            g=r.choice(lo+hi)
            h=0
        p.append((f,g,h))
        r.choice([lo,hi]).append(i)
    return tuple(p)


if __name__=='__main__':
    F.options=lambda p:()
    d=Counter()
    for h,n in [(3,3),(3,4),(4,3),(5,3)]:
        for p in tables(h,n):check(p,d,True)
        print(h,n,d,flush=True)
    r=Random(8125)
    for i in range(20000):
        check((gen if i%2 else family)(r),d,False)
    print("OK",d)
