"""Verify guard insertion morphisms and subsequent interval reductions."""
from collections import Counter
from random import Random
from functools import lru_cache
from free_third import *
import free_third as F
from free_solver import normalize
from free_bms import tables,control


@lru_cache(8000)
def old(p):
    if z:=normalize(p,budget=0):
        return z.answer


def check_guard(p,t,positive,d,r,deep):
    s=insert(p,t,positive)
    if not s:
        return
    d['positive' if positive else 'general']+=1
    if deep and (x:=old(p)) and (y:=old(s)):
        assert y<=x,(fmt(p),t,fmt(x),fmt(y))
        d['old-bound']+=1
    for _ in range(12):
        if len(p)==t or len(p)>70:
            break
        k=r.choice([0,1,1,2])
        if p[-1][2]!=t:
            q=expand(p,k)
            b=expand(s,k)
            if len(q)>t:
                assert insert(q,t,positive)==b,(p,q,s,b,k,t)
            else:
                # With no suffix left the inserted G/H must disappear as well.
                assert False,(fmt(p),t,positive)
            p,s=q,b
            d['inside']+=1
        else:
            a=expand(p,k+1)
            b=expand(s,k)
            jump=len(p)-t-1
            assert a[:t]==b[:t] and a[t+jump][2]==b[t][2]==0
            for j in (0,1):
                v=t+1+jump
                if not b[t][j]:
                    continue
                while v>t:
                    v=a[v-1][j]
                assert v==t,(a,b,t,j)
            assert a[t+jump+1:]==tuple(tuple(x+jump if x>t else x for x in c)
                                      for c in b[t+1:]),(p,k,t,a,b)
            d['outer']+=1
            break


def test(p,d,r,deep):
    d['input']+=1
    if can_raise(p):
        q=raised(p)
        for k in range(5):
            refine(p,k)
            d['terms']+=1
        d['applicable']+=1
        if marked(q):
            d['marked']+=1
        if deep and (x:=old(p)) and (y:=old(q)):
            assert y<=x and (not marked(q) or y==x),(fmt(p),fmt(q),fmt(x),fmt(y))
            d['old-raise']+=1
    if deep:
        for i in range(1,len(p)):
            for j in [True,False]:
                if any(i in c for c in p[i:]):
                    check_guard(p,i,j,d,r,True)


def generated(r):
    t=r.randrange(1,4)
    p=[tuple(r.randrange(i+1) for _ in range(3)) for i in range(t)]
    p[-1]=p[-1][:2]+(0,)
    active=[t]
    p.append((t,t,t))
    active.append(t+1)
    for i in range(t+2,t+r.randrange(3,9)):
        if r.randrange(2):
            p.append((r.randrange(t,i),r.choice(active),r.choice(active)))
            active.append(i)
        else:
            p.append((r.randrange(t+1,i),r.choice([0]+list(range(t+1,i))),0))
    q=r.choice(active[1:])
    return tuple(p)+((p[q-1][0],q,t),),t


if __name__=='__main__':
    F.upper=lambda *args:None
    d=Counter()
    r=Random(123497)
    for h,n in [(3,3),(3,4)]:
        for p in tables(h,n):
            test(p,d,r,True)
    print('small',d,flush=True)
    for j in range(2500):
        p,t=generated(r)
        test(p,d,r,j%100==0)
        check_guard(p[:-1],t,True,d,r,False)
    print("OK",d)
