"""Check the last-step formula against the other methods and term inequalities."""
from __future__ import annotations
from collections import Counter
from types import SimpleNamespace
from random import Random
import free_solver
from free_flow_length import *
from free_bms import expand,turn
from free_pair import fill
from free_fan import o
from check_free_stable import tables2


c=Counter()


@lru_cache(4096)
def read(p):
    if a:=free_solver.normalize(p,budget=0):
        return a.answer


def check(p,b=2,deep=False):
    if last(p)!=len(p):return
    x=ONE if b==2 else free_solver.simple_red(p[:b-1],read(p[:b-1])) if read(p[:b-1]) else None
    if not x:return
    n=read(p[:-1])
    if not n:return
    c['active']+=1
    a=active(p,b,x,n)
    if not a:
        c['outside']+=1
        return
    y=red(p,b,x)
    assert standard(a) and y<=a and a>n,(p,b,a,y,n)
    if b>2:c['background']+=1
    else:assert a<=red(fill(p,2))
    if z:=read(p):
        assert z==a,(p,b,a,z,cost(p,b,x))
        c['other']+=1
    else:c['new']+=1
    if deep:
        for i in range(3):
            q=expand(p,i)
            if len(q)<=15 and (u:=read(q)):
                assert u<a,(p,b,i,a,u)
                c['terms']+=1
        q=turn(p)
        if flat(q,b) and len(q)<=15 and (t:=solve(q,b,x,read)):
            assert t==a,(p,b,q,t,a)
            c['turn']+=1
    c['success']+=1


def run():
    for k in range(2,6):
        for i,p in enumerate(tables2(k)):
            check(p,2,k<=4 or i%19==0)
        print(k,c,flush=True)
    r=Random(830)
    for j in range(3500):
        b=r.randrange(2,6)
        p=ONE
        for i in range(2,b):
            p+=((r.randrange(i),r.randrange(i)),)
        for i in range(b,r.randrange(b+2,b+9)):
            p+=((r.choice([0,1,*range(b,i)]),r.choice([0,1,b] if i>b else [0,1])),)
        check(p,b,j%43==0)
        if j%500==499: print(j,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    free_solver.free_flow_length=SimpleNamespace(solve=lambda *a:None)
    run()
