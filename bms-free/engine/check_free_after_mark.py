"""Test the lower index, the exact cases, and changes of outer prefix."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace
import free_solver

from free_after_mark import *
from free_band import state
from free_bms import expand,turn
from free_bounds import relaxation
from free_port import glue
from free_open_high import difference
from free_activity import last

rng=Random(17504)
c=Counter()
bases=list(map(parse,['00','00 10','00 11','00 00','00 01 22','00 11 22','00 01 02 10']))


def tables(k,external):
    for p in product(*(product(range(i),
                  (0,) if i==1 else (1,) if i==2 else
                  [0]+list(range(1 if external else 2,min(4,i))))
                  for i in range(1,k+1))):
        if any(f==1 for f,g in p[1:]):yield p


def check(u,a,deep):
    z=state(a)
    p=glue(a,u)
    s=len(a)+1
    v=bounds(p,s,z.x)
    assert v
    c['all']+=1
    if o.level(v.lower):c['large']+=1
    ans=solve(p,s,z.n,z.x)
    if ans:
        c['exact']+=1
        if not p[s-1][0]:c['late mark']+=1
        if any(g==1 for f,g in p[s:]):c['late high']+=1
    if not deep:return
    q=a+((1,1),)+tuple((f if f>s else s,g) for f,g in p[s:])
    assert relaxation(p,q)
    top=times(z.n,v.upper)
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
            assert z.x<x<=v.upper
            if ans:assert ans.x==x
            y=o.read_standard(x)
            i=o.read_standard(z.x)
            fee=(difference(index(i),index(y)) if index(i)!=index(y)
                 else difference(o.log(i),o.log(y)))
            assert o.cmp(v.lower,fee)<=0,(fmt(p),v,fmt(x),o.show(fee))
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
    free_solver.free_after_mark=SimpleNamespace(auto=lambda *args:None)
    for n in range(3,k+1):
        for j,p in enumerate(tables(n,True)):
            check(p,ONE,n<=4 or n==5 and j%3==0 or j%127==0)
        print(n,c,flush=True)
    for j in range(trials):
        q=ONE+((rng.randrange(2),1),)
        for i in range(3,rng.randrange(4,12)):
            q+=((rng.choice([0,1,*range(i)]),rng.randrange(min(4,i))),)
        if any(f==1 for f,g in q):
            check(q,rng.choice(bases),j%7==0)
        if j%1000==999:print(j+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*(map(int,argv[1:]) if len(argv)>1 else (5,4000)))
