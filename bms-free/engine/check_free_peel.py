"""Interval rewrites, comparisons with other rules and actual expansions."""
from collections import Counter
from random import Random
from parents import standard
from free_bms import tables,expand,control
from free_peel import *
from free_visible import eligible
import free_peel
from free_solver import normalize


def check(p,d,deep):
    d['seen']+=1
    if eligible(p):
        d['interval']+=1
        return
    prev=len(p)
    z=0
    for q,a,b in steps(p):
        validate(q)
        assert a<prev,(fmt(p),fmt(q),a,b,prev)
        prev=a
        if a:
            z+=1
            if all(t!=a or i>b for t,i in failures(q)):
                assert Box(q,a,b).valid()
                d['peels']+=1
    if candidate(p):
        assert not a,(fmt(p),fmt(q))
        d['direct']+=1
    assert eligible(q)==(not a)
    if a:
        return
    d['new']+=1
    d['multi']+=int(z>1)
    if not deep:
        return
    v=visible(q)
    assert v and standard(v)
    if t:=normalize(p,budget=0):
        assert v==t.answer,(fmt(p),fmt(q),fmt(v),t)
        d['other']+=1
    last=None
    for k in (0,1,3):
        b,ok=reduce(expand(p,k))
        if not ok:
            continue
        w=visible(b)
        assert w<v and (not control(p[-1]) or last is None or last<w),(fmt(p),k,fmt(v),fmt(w))
        d['terms']+=1
        last=w


if __name__=='__main__':
    d=Counter()
    free_peel.solve=lambda q:None
    for n in range(2,7):
        for p in tables(2,n):
            check(p,d,n<=5)
        print(n,d,flush=True)
    r=Random(5926)
    for j in range(10000):
        n=r.randrange(7,15)
        p=tuple((r.randrange(i),r.randrange(i) if r.randrange(3) else 0) for i in range(1,n+1))
        check(p,d,j<2000)
    print('OK',d)
