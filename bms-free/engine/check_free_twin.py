"""Exhaust three-target inputs with arbitrary separation of the last targets."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace
import free_solver
from check_free_after_mark import bases
from free_band import state
from free_bms import expand,turn
from free_elevate import raise_seed
from free_low_prefix import profile
from free_port import glue
from free_twin import *

rng=Random(84236)
c=Counter()


def check(p,b,a,deep):
    t=state(a)
    full=glue(a,p)
    ans=solve(p,b,t.n,t.x)
    assert ans
    v=weight(p,b)
    i,crit=boundary(p,b)
    c['all']+=1
    c['critical' if crit else 'large' if i>b else 'stable']+=1
    if b>3:c['remote']+=1
    if a!=ONE:c['prefix']+=1
    assert o.cmp(v,FIRST)>=0 and standard(ans.n)
    if crit:
        if any(z.formal!=z.marks for z in steps(p,b)):c['corrected']+=1
    if not any(g==1 for f,g in p[2:]):
        q=ONE+tuple((f-1,g-1 if g else 0) for f,g in p[2:])
        assert v==raise_seed(profile(q,b-1)).formal,(fmt(p),b)
        c['single']+=1
    if not deep:return
    if old:=free_solver.normalize(full,budget=0):
        assert ans.n==old.answer,(fmt(full),b,ans,old)
        c['prior']+=1
        x=free_solver.simple_red(full,old.answer)
        if x:
            assert ans.x==x
            c['red']+=1
    for j in (1,2):
        q=expand(full,j)
        if len(q)<=12 and (r:=free_solver.normalize(q,budget=0)):
            assert r.answer<ans.n,(fmt(full),j,r,ans)
            c['terms']+=1
    q=turn(full)
    if len(q)<=12 and (r:=free_solver.normalize(q,budget=0)):
        assert r.answer==ans.n,(fmt(full),r,ans)
        c['turn']+=1


def run(width,trials):
    free_solver.free_twin=SimpleNamespace(auto=lambda *a:None)
    for n in range(4,width+1):
        for b in range(3,n):
            for j,t in enumerate(product(*(product(range(2,i),[0,1,2]+([b] if i>b else []))
                                         for i in range(3,n+1)))):
                if b not in {g for f,g in t} or 2 not in {g for f,g in t}:continue
                check(ONE+((1,1),)+t,b,ONE,n<=5 or n==6 and j%2==0 or j%103==0)
            print(n,b,c,flush=True)
    for j in range(trials):
        n=rng.randrange(5,13)
        b=rng.randrange(3,n)
        p=ONE+((1,1),)
        for i in range(3,n+1):
            p+=((rng.randrange(2,i),rng.choice([0,1,2]+([b,b] if i>b else []))),)
        if any(g==2 for f,g in p):check(p,b,rng.choice(bases),j%19==0)
        if j%1000==999:print(j+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*(map(int,argv[1:]) if len(argv)>1 else (6,4000)))
