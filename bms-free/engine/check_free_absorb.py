"""Exercise the local epsilon bound on flat layers with a variable background."""
from random import Random
from collections import Counter
from types import SimpleNamespace
import free_solver
from free_bms import expand,turn
from free_absorb import *
from free_pair import fill
from check_free_stable import tables2
from free_weighted import scan
from free_loose import group,Tree
from arithmetic import next_epsilon
from parents import diagonal


c=Counter()


def check(p,b,extra=False):
    n=x=ONE
    if b>2:
        v=free_solver.normalize(p[:b-1],budget=0)
        if not v or not (x:=free_solver.simple_red(p[:b-1],v.answer)):
            return
        n=v.answer
    c['tried']+=1
    a=solve(p,b,n,x)
    if not a:return
    c['hit']+=1
    y=red(p,b,x)
    assert y==log_head(y) and a>=y
    if b>2:c['long']+=1
    if not extra:return
    t=Tree(b,len(p),())
    for d in {ONE,diagonal(2,2),x}:
        if d>=y:continue
        z=group(p,t,d)
        _,u=scan(z)
        assert u<=y
        if len(z)>1:assert scan(z[:-1])[1]<y
        c['open']+=1
    if before:=free_solver.normalize(p,budget=0):
        c['known']+=1
        assert before.answer==a,(p,b,before,a)
    if b==2:assert a<=red(fill(p,2))
    for j in range(3):
        q=expand(p,j)
        if len(q)>15:continue
        v=free_solver.normalize(q,budget=0)
        if v:
            c['terms']+=1
            assert v.answer<a,(p,b,j,a,v)
    if a2:=solve(turn(p),b,n,x):
        c['turn']+=1
        assert a==a2


def run():
    for k in range(2,7):
        for i,p in enumerate(tables2(k)):
            check(p,2,k<5 or i%61==0)
        print(k,c,flush=True)
    r=Random(8291)
    for j in range(6000):
        b=r.randrange(2,6)
        p=ONE
        for i in range(2,b):
            p+=((r.randrange(i),r.randrange(i)),)
        for i in range(b,r.randrange(b+2,b+10)):
            p+=((r.choice([0,1,*range(b,i)]),r.choice([0,1,b] if i>b else [0,1])),)
        check(p,b,j%28==0)
    print('OK',c)


if __name__=='__main__':
    free_solver.free_absorb=SimpleNamespace(solve=lambda *a:None)
    run()
