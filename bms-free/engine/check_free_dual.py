"""Exhaust all allowed high targets; compare against earlier independent rules."""
from collections import Counter
from types import SimpleNamespace
from random import Random
from sys import argv
import free_solver
from free_dual import *
from free_bms import expand,turn,marked
from free_pair import fill
from free_flow_length import cost
from check_free_stable import tables2


def stress(trials,seed=87646,size=9):
    r=Random(seed)
    seeds=['00 01 22','00 01 22 32','00 00 22','00 00 22 32','00 01 21 22',
           '00 00 11 22','00 00 21 22','00 00 22 31','00 00 01 22 32','00 01 22 32 42',
           '00 00 22 30 32','00 00 22 32 42','00 00 22 32 42 52','00 01 22 32 42 52']
    for _ in range(trials):
        p=parse(r.choice(seeds))
        t=len(p)
        for i in range(t+1,r.randrange(t+3,t+size)):
            g=r.choice((0,0,1,1,2,2))
            f=r.choice([0,0,1,1,*range(t+1,i)])
            p+=((f,g),)
        p+=(r.choice(((0,2),(2,0),(0,2),(2,0),(2,1),(len(p),2),(len(p),0))),)
        yield p


def check(p,c,deep):
    z=state(p)
    n,x,gamma=z
    assert standard(n) and standard(x) and n>=x and red(p)==x,(p,z)
    r=last(p)
    assert gamma==log_head(state(p[:r]).n)
    if r==len(p):
        u=state(p[:-1])
        assert u.x<x and u.n<n
        if p[-1][0]!=1 or p[-1][1]==2:
            a=cost(p,2,ONE)
            if not a.global_bound:
                c['local gaps']+=1
                deep=True
    assert not marked(p) or not standard(p) or p==n
    if deep or marked(p):
        assert n<=red(fill(p,2))
        if old:=free_solver.normalize(p,budget=0):
            assert old.answer==n,(p,z,old)
            c['other']+=1
        if deep and any(p[-1]):
            previous=()
            for j in range(3):
                q=expand(p,j)
                v=state(q)
                if v:
                    assert previous<v.n<n and v.x<=x,(p,j,q,z,v)
                    previous=v.n
                    c['terms']+=1
                elif len(q)<=10 and (old:=free_solver.normalize(q,budget=0)):
                    assert previous<old.answer<n,(p,j,q,z,old)
                    previous=old.answer
                    c['outside terms']+=1
            if (a:=state(turn(p))):
                # At a low cut in 1 the copied root has a new physical label.
                assert a.n==n and (p[-1]==(1,0) or a==z),(p,z,a)
                c['turn']+=1
    c['solved']+=1


def run(size=6,trials=2500):
    c=Counter()
    for k in range(2,size+1):
        for i,p in enumerate(tables2(k)):
            check(p,c,k<=4 or i%71==0)
        print(k,c,flush=True)
    if size==6:assert c['solved']==123592
    for i,p in enumerate(stress(trials)):
        check(p,c,i%139==0)
        if i%500==499: print('stress',i,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    free_solver.free_dual=free_solver.free_flow_length=SimpleNamespace(solve=lambda *a:None)
    free_solver.free_band=SimpleNamespace(solve=lambda *a:None,state=lambda *a:None,flat=lambda *a:False)
    run(*(int(s) for s in argv[1:]))
