from collections import Counter
from random import Random
from free_bms import tables,fmt
from free_fan_length import solve as fan
from free_activity import changes,term,last,screens
from free_lift import solve as lift,domain


def check(p,d,extra=None):
    n=len(p)
    d['input']+=1
    zeros=[i for i,(f,g) in enumerate(p,1) if not f]
    if not any(p[-1]):
        return
    for t in [(i,) for i in zeros]+([extra] if extra else []):
        active=last(p,t)==n
        d['colored']+=1
        for k in (1,2,3):
            q,m=term(p,k,t)
            new=last(q,m)
            assert (new>=n)==active,(fmt(p),t,fmt(q),m,new,active)
            if active:
                assert new>=n+(k-1)*(n-(p[-1][1] or p[-1][0])),(fmt(p),t,k,new)
            d['transport']+=1
    if domain(p) and n<=5:
        old=lift(p[:-1]) if len(p)>1 and domain(p[:-1]) else fan(p[:-1])
        v=lift(p)
        if old and v:
            assert (old.x<v.x)==(last(p)==n),(p,old,v,last(p))
            d['count']+=1


if __name__=='__main__':
    d=Counter()
    for n in range(2,6):
        for p in tables(2,n):
            check(p,d)
        print(n,d,flush=True)
    r=Random(19820)
    for _ in range(12000):
        n=r.randint(6,18)
        p=tuple((r.randrange(i) if r.randrange(3) else 0,r.randrange(i)) for i in range(1,n+1))
        check(p,d,tuple(i for i,(f,g) in enumerate(p,1) if not f and r.randrange(2)))
    print('OK',d)
