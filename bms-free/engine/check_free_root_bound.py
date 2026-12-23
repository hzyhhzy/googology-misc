"""Verify off-axis local fans, extra high targets, and upper certificates."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace

import free_solver
from free_bms import expand,turn,tables
from free_bounds import relaxation
from free_root_bound import *
from check_free_delayed_root import THIRD
from free_stratum import cost

c=Counter()
rng=Random(736132)


def check(p,deep):
    if not any(g==2 for f,g in p) or not any(f==2 for f,g in p):return
    if not (hi:={g for f,g in p if g>2}):return
    c['input']+=1
    ans=solve(p)
    if ans:
        c['exact']+=1
        if min(hi)>3:c['remote']+=1
        if len(hi)>1:c['shortcut']+=1
    if not deep:return
    u=complete(p)
    assert relaxation(ONE+((p[1][0],1),)+p[2:],u)
    y=upper(u)
    if a:=free_solver.normalize(p,budget=0):
        c['old']+=1
        assert a.answer<=y,(fmt(p),a,fmt(y))
        if ans:
            assert ans.n==a.answer,(fmt(p),ans,a)
            c['old exact']+=1
        x=free_solver.simple_red(p,a.answer)
        if x:
            c['X']+=1
            if ans:assert x==ans.x
    else:x=None
    for b in hi:
        t=narrow(p,b)
        v=lower(p,b)
        if not v:continue
        c['lower']+=1
        assert count(t,b)==count(t,b,SECOND,THIRD)
        if x:
            a=o.read_standard(x)
            fee=index(a) or o.log(a)
            assert fee and o.cmp(v.delta,B(fee))<=0,(fmt(p),b,fmt(x),o.show(v.delta))
    if not ans:return
    for j in (1,2):
        q=expand(p,j)
        if len(q)<=12 and (v:=free_solver.normalize(q,budget=0)):
            assert v.answer<ans.n,(fmt(p),fmt(q),ans,v)
            c['term']+=1
    if any(p[-1]):
        q=turn(p)
        if len(q)<=12 and (v:=free_solver.normalize(q,budget=0)):
            assert v.answer==ans.n
            c['turn']+=1


def run(width,extra):
    free_solver.free_root_bound=SimpleNamespace(auto=lambda *a:None)
    for n in range(4,width+1):
        for j,p in enumerate(tables(2,n)):
            check(p,n<=5 or j%41==0)
        print(n,c,flush=True)
    for j in range(extra):
        p=ONE
        n=rng.randrange(5,11)
        b=rng.randrange(3,n)
        for i in range(2,n+1):
            g=rng.choice([0,1,2,b,rng.randrange(i)])
            p+=((rng.choice([1,2,rng.randrange(i),rng.randrange(i)])%i,g%i),)
        check(p,j%6==0)
        if j%1000==999:print(j+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*(map(int,argv[1:]) if len(argv)>1 else (5,4000)))
