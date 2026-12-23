"""Check both orders of the first two returns and the delayed lower bound."""
from collections import Counter
from random import Random
from types import SimpleNamespace

import free_solver
from check_free_after_mark import tables,bases
from free_band import state
from free_bms import expand,turn
from free_bounds import relaxation
from free_port import glue
from free_delayed_root import *
from free_forest import LAMBDA

rng=Random(328901)
c=Counter()
THIRD=o.encode(phi(FIRST,o.read_standard(SECOND)))


def check(u,a,deep):
    z=state(a)
    p=glue(a,u)
    s=len(a)+1
    v=bounds(p,s,z.x)
    c['all']+=1
    if not v:return
    c['bounds']+=1
    assert reduce(p,s)==u
    if v.anchor>s:c['delayed']+=1
    ans=solve(p,s,z.n,z.x)
    if ans:
        c['exact']+=1
        if v.anchor>s:c['delayed exact']+=1
        if not p[s-1][0]:c['late mark']+=1
    if not deep:return
    assert value(u,SECOND,THIRD)==value(u),(fmt(u),value(u,SECOND,THIRD),value(u))
    c['bases']+=1
    q=a+((1,1),)+tuple((f if f>s else s,g) for f,g in p[s:])
    assert relaxation(a+((p[s-1][0],1),)+p[s:],q)
    top=times(z.n,v.y)
    old=free_solver.normalize(p,budget=0)
    if old:
        c['old']+=1
        assert old.answer<=top
        if ans:
            assert ans.n==old.answer,(fmt(p),v,ans,old)
            c['old exact']+=1
        x=free_solver.simple_red(p,old.answer)
        if x:
            c['X']+=1
            assert z.x<x<=v.y,(fmt(p),v,fmt(x))
            if ans:assert ans.x==x
            y=o.read_standard(x)
            i=o.read_standard(z.x)
            fee=(difference(index(i),index(y)) if index(i)!=index(y)
                 else difference(o.log(i),o.log(y)))
            assert o.cmp(fee,LAMBDA)>=0 or o.cmp(v.delta,B(fee))<=0,(fmt(p),v,fmt(x),o.show(fee))
    if not ans or not any(p[-1]):return
    for j in (1,2):
        q=expand(p,j)
        if len(q)<=12 and (w:=free_solver.normalize(q,budget=0)):
            assert w.answer<ans.n,(fmt(p),fmt(q),v,w,ans)
            c['terms']+=1
    q=turn(p)
    if len(q)<=12 and (w:=free_solver.normalize(q,budget=0)):
        assert w.answer==ans.n,(fmt(p),fmt(q),v,w,ans)
        c['turn']+=1


def run(k,trials):
    free_solver.free_delayed_root=SimpleNamespace(auto=lambda *args:None)
    for n in range(3,k+1):
        for j,p in enumerate(tables(n,True)):
            for g in (0,1):
                check(ONE+((p[1][0],g),)+p[2:],ONE,n<=4 or n==5 and j%5==0 or j%97==0)
        print(n,c,flush=True)
    for j in range(trials):
        q=ONE
        for i in range(2,rng.randrange(4,12)):
            q+=((rng.choice([0,1,*range(i)]),rng.randrange(min(4,i))),)
        check(q,rng.choice(bases),j%6==0)
        if j%1000==999:print(j+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*(map(int,argv[1:]) if len(argv)>1 else (5,4000)))
