"""Cross-check the index after a critical inner activation and the length test."""
from collections import Counter
from random import Random
from types import SimpleNamespace
from free_elevate_critical import *
from free_elevate import raise_seed
from free_port import on,glue
from free_bms import expand,turn
from free_bounds import closure
from check_free_stable import tables2
from parents import standard
import free_solver
from free_open_high import lift,specialize
from free_stratum import lower
from free_stable import play,BASE_ORD

rng=Random(72002)
c=Counter()
base=list(map(parse,['00','00 10','00 01','00 11','00 00 22','00 11 22 10','00 11 22 33 00']))


def check(t,deep=False):
    c['all']+=1
    w=key(t)
    if not w:return
    c['hit']+=1
    a=raise_seed(profile(t))
    raw=lower(t)
    assert o.cmp(raw,w)<=0
    if w!=raw:c['corrected']+=1
    for d in (BASE_ORD,o.read_standard(parse('00 11 22 33'))):
        u=play(profile(t),d)
        assert lift(u,d)==w and specialize(w,d)==u,(t,w,u,d)
        c['base']+=1
    q=rng.choice(base) if deep else ONE
    z=free_solver.normalize(q,budget=0)
    x=free_solver.simple_red(q,z.answer)
    p=glue(q,on(t))
    b=len(q)+1
    y=red(p,b,x)
    assert standard(y) and y==a.apply(x),(fmt(t),fmt(y),fmt(a.apply(x)))
    if w==FIRST:c['boundary']+=1
    elif o.cmp(w,FIRST)<0:c['small']+=1
    else:c['large']+=1
    if last(t)==len(t):c['active']+=1
    if boundary(t)[0]<len(t):c['later']+=1
    v=solve(p,b,z.answer,x)
    if v:
        assert v.x==y and standard(v.n)
        c['length']+=1
    if not deep:return
    if h:=free_solver.normalize(p,budget=0):
        assert y<=h.answer and (not v or v.n==h.answer),(p,x,y,v,h)
        c['old']+=1
        if r:=free_solver.simple_red(p,h.answer):
            assert r==y,(p,x,r,y,h)
            c['old red']+=1
        if v:c['old length']+=1
    if len(p)<=12:
        upper=free_solver.marked_nf(closure(p))
        assert y<=upper and (not v or v.n<=upper),(p,x,y,v,upper)
        c['marked upper']+=1
    if not any(p[-1]):return
    for j in range(3):
        u=expand(p,j)
        if len(u)>12:continue
        h=free_solver.normalize(u,budget=0)
        if h:
            assert not v or v.n>h.answer,(p,j,u,v,h)
            c['terms']+=1
            if r:=free_solver.simple_red(u,h.answer):
                assert r<=y and (r<y)==(last(t)==len(t)),(p,j,u,y,r)
                c['red terms']+=1
        if r:=red(u,b,x):
            assert r<=y and (r<y)==(last(t)==len(t)),(p,j,u,y,r)
            c['local terms']+=1
    u=turn(p)
    if len(u)<=12 and (h:=free_solver.normalize(u,budget=0)):
        assert not v or v.n==h.answer,(p,v,h)
        c['turn']+=1


def run(k,randoms):
    free_solver.free_elevate_critical=SimpleNamespace(solve=lambda *a,**kw:None,red=lambda *a:None)
    for s in ('00 00 22 32 42 51 00 72 10 80','00 10 22 31','00 00 22 31 10'):
        check(parse(s),True)
    for j in range(2,k+1):
        for i,t in enumerate(tables2(j)):
            check(t,j<=4 or i%(17 if j==5 else 181)==0)
        print(j,c,flush=True)
    for i in range(randoms):
        k=rng.randrange(2,5)
        t=ONE+((rng.randrange(2),0),)+tuple((j,2) for j in range(2,k+1))+((k+1,1),)
        t+=tuple((rng.randrange(j),rng.randrange(3)) for j in range(k+2,rng.randrange(k+2,12)))
        check(t,i%9==0)
        if (i+1)%1000==0:print(i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    import sys
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,4000)))
