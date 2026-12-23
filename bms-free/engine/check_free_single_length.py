"""Check the active length and the passive packet reduction independently."""
from types import SimpleNamespace
from free_bms import control,expand,turn
from free_splice import clear
import free_solver
from free_solver import simple_red
from free_single_length import *
from free_solver import normalize as nf
import free_flat
from itertools import product
from collections import Counter
from random import Random
r=Random(131)
c=Counter()
def check(p,compare=True):
    z=solve(p)
    assert z,fmt(p)
    c['in']+=1
    if visible(p)<len(p):c['tail']+=1
    if p[1][1]==1:
        old=free_flat.solve(p)
        assert z==old,('old',fmt(p),z,old)
        c['flat']+=1
        if compare:
            i=visible(p)
            t=((0,2),)+tuple((f-1 if f else 0,1 if g==2 else 2 if g else 0)
                          for f,g in p[2:i])
            assert free_flat.packet(t,z.x)==packet(p[1:i],2,z.x)
            c['packet']+=1
    elif compare:
        a=nf(p,budget=0)
        if a:
            c['cross']+=1
            assert z.n==a.answer,('old',fmt(p),fmt(z.n),fmt(a.answer),a.proof)
        elif c['in']%30==0 and (a:=nf(p,budget=2)):
            assert z.n==a.answer,('old',fmt(p),fmt(z.n),fmt(a.answer),a.proof)
    if len(p)<=5 and compare and any(g for f,g in p[visible(p):]):
        a=nf(clear(p,visible(p)),budget=0)
        if a:
            assert z.n==a.answer,('clear',fmt(p),fmt(z.n),fmt(a.answer))
            c['clear']+=1
    if not compare or not control(p[-1]):return
    q=turn(p)
    if domain(q):
        u=solve(q)
        assert z==u,(fmt(p),z,fmt(q),u)
        c['turn']+=1
    for i in range(3):
        q=expand(p,i)
        if domain(q) and (u:=solve(q)):
            assert u.n<z.n and u.x<=z.x,(fmt(p),z,i,fmt(q),u)
            c['term']+=1

if __name__=='__main__':
    free_solver.free_single_length=SimpleNamespace(domain=domain,solve=lambda *a,**kw:None)
    for n in range(2,7):
        for g in (0,1):
            for w in product(*(product([0]+list(range(2,i)),range(3)) for i in range(3,n+1))):
                check(((0,0),(1,g))+w,n<=5 or c['in']%5==0)
        print(n,c,flush=True)
    for _ in range(5000):
        p=parse(r.choice(('00 10','00 10 22','00 10 22 31','00 10 22 01 31','00 10 20 21','00 10 21 32','00 11')))
        n=r.randint(len(p)+1,len(p)+6)
        for i in range(len(p)+1,n):
            p+=((r.choice([0]+list(range(2,i))),r.randrange(3)),)
        p+=((0,2),)
        check(p,_%6==0)
    print(c)
    for _ in range(3000):
        a=parse(r.choice(('00 10','00 00','00 11 10','00 10 01','00 11 01','00 00 21','00 10 11','00 11 22 02')))
        b=len(a)+1
        t=nf(a,budget=0).answer
        x=simple_red(a,t)
        p=a+((1,r.randrange(2)),)
        for i in range(b+1,b+1+r.randrange(1,5)):
            p+=((r.choice([0]+list(range(b,i))),r.choice((0,1,b))),)
        if not (z:=solve(p,b,t,x)):
            continue
        c['prefixed']+=1
        assert z.x<=z.n and z.n>t
        if _%3==0 and (u:=nf(p,budget=0)):
            assert z.n==u.answer,('prefix',fmt(p),fmt(z.n),fmt(u.answer),u.proof)
            c['prefixed-cross']+=1
        for i in range(3):
            q=expand(p,i)
            if domain(q,b) and (u:=solve(q,b,t,x)):
                assert u.n<z.n and u.x<=z.x,(fmt(p),z,i,fmt(q),u)
                c['prefixed-term']+=1
    print('OK',c)
