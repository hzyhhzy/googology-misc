"""Active and passive roots, including three successive private positions."""
from collections import Counter
from random import Random
from types import SimpleNamespace

from check_free_stable import tables2
from free_band import state
from free_bms import turn,expand
from free_box import Box
from free_port import on,glue
from free_root_band import *
import free_solver


c=Counter()
rng=Random(4683)
bases=list(map(parse,['00','00 10','00 11','00 00 22','00 01 22 20','00 10 00','00 11 22']))


def verify(t,a,deep):
    base=state(a)
    p=glue(a,on(t))
    r=last(t)
    b=len(a)+1
    hard=r>1 and any(g==2 for f,g in t[r:])
    v=solve(p,b,base)
    assert last(p)==len(a)+r and v.x==red(p,b,base.x)
    assert v.gamma==log_head(extend(t[:r],base).n)
    c['tables']+=1
    if hard:
        c['three']+=1
        if t[r-1][1]==1:c['last tag']+=1
        if any(g==1 for f,g in t[r:]):c['mixed']+=1
    if not deep:return
    for j in range(r+1,len(t)+1):
        assert extend(t[:j-1],base).n<extend(t[:j],base).n
    todo=[(p,'known')]
    if any(p[-1]) and len(p)<10:todo.append((turn(p),'turn'))
    if hard:
        box=Box(p,b+1,b+r-1)
        assert box.valid()
        w=box.result()
        if len(w)<=12:todo.append((w,'box'))
    for q,k in todo:
        if z:=free_solver.normalize(q,budget=0):
            assert z.answer==v.n,(fmt(t),fmt(a),fmt(p),fmt(q),v,z)
            c[k]+=1
            if hard:c[k+'-three']+=1
            if k=='known' and (x:=free_solver.simple_red(q,z.answer)):
                assert x==v.x,(fmt(t),fmt(a),x,v)
                c['red']+=1
    if any(p[-1]):
        for i in (1,2):
            q=expand(p,i)
            if len(q)<13 and (z:=free_solver.normalize(q,budget=0)):
                assert z.answer<v.n,(t,a,q,z,v)
                c['terms']+=1


def run(k,randoms):
    free_solver.free_root_band=SimpleNamespace(solve=lambda *a:None,red=lambda *a:None)
    for j in range(1,k+1):
        for i,t in enumerate(tables2(j)):
            verify(t,ONE,j<=4 or j==5 and i%5==0 or i%89==0)
        print(j,c,flush=True)
    for i in range(randoms):
        t=ONE+((1,rng.randrange(2)),)
        for j in range(2,rng.randrange(2,8)):
            t+=((rng.randrange(2,j+1),rng.randrange(3)),)
        h=len(t)
        u=((0,2),)+tuple((rng.choice([0,*range(h+1,j)]),rng.randrange(3))
                        for j in range(h+2,rng.randrange(h+2,h+8)))
        verify(t+u,rng.choice(bases),i%9==0)
        if i%2000==1999:print(i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    import sys
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,3000)))
