"""Check the enlarged-letter quotient, the two resets, and the passive tail."""
from collections import Counter
from random import Random
from types import SimpleNamespace
from free_marker import *
from free_bms import expand,tables,turn
from free_port import on
from free_projection import projection
from free_band import state
from free_elevate import solve as lifted
from check_free_stable import tables2
import free_solver

rng=Random(19877)
c=Counter()
bg=list(map(parse,['00','00 00','00 01','00 11','00 10 00','00 00 22',
                   '00 11 22','00 11 22 10 00','00 01 22 10 40 20',
                   '00 11 00 10','00 11 00 20']))


def read(p):
    if z:=state(p):return z
    if h:=free_solver.normalize(p,budget=0):
        if x:=free_solver.simple_red(p,h.answer):
            if q:=free_solver.normalize(p[:last(p)],budget=0):
                return State(h.answer,x,log_head(q.answer))


def compare(p,v,key,deep):
    assert v.n and standard(v.n) and v.x<=v.n,(p,v)
    c[key]+=1
    if not deep:return
    if z:=read(p):
        assert z==v,(key,p,z,v)
        c['old '+key]+=1
    if not any(p[-1]):return
    for j in range(3):
        u=expand(p,j)
        if len(u)<=12 and (z:=free_solver.normalize(u,budget=0)):
            assert z.answer<v.n,(p,u,v,z)
            c['terms']+=1
    if len(t:=turn(p))<=12 and (z:=free_solver.normalize(t,budget=0)):
        assert z.answer==v.n,(p,t,v,z)
        c['turn']+=1


def check(t,a,deep=False):
    if cuts(t) is None:return
    z=read(a)
    if len(cuts(t))>1:c['several']+=1
    i=len(a)+1
    if deep:
        v=counts(t,z.x)
        h=glue(a+ONE,t)
        r=tuple(prefixes(t,State(plus(z.n,ONE),z.x,z.gamma)))
        if (m:=projection(h,{i})) is not None:
            assert v[-1]==m,(t,a,h,m,v)
            c['direct']+=1
        if u:=read(h):
            assert r[-1]==u,(t,a,u,r)
            c['inserted']+=1
        e=next_epsilon(next_epsilon(r[-1].n))
        assert tuple(divide(u.n,e) for u in prefixes(t,State(e,z.x,z.gamma)))==v
        c['other weight']+=1
    p=glue(a,on(t))
    q=p[:i-1]+((0,1),)+p[i:]
    v=solve(q,i,z)
    compare(q,v,'off',deep)
    if all(f for f,g in t[1:]) and (olda:=lifted(q,i,z.n,z.x)):
        assert v.n==olda.n,(q,v,olda)
        c['positive']+=1
    if y:=solve(p,i,z):
        compare(p,y,'no return',deep)
    if last(t)!=len(t):return
    if len(t)>5 and not deep:return
    if u:=read(p):
        h=p+((0,i),)
        if rng.randrange(2):
            h+=((len(p)+1,1),(len(p)+1,i))
        w=passive(h,read)
        assert w
        compare(h,w,'passive',deep)


def run(k,randoms):
    free_solver.free_marker=SimpleNamespace(solve=lambda *a,**kw:None,passive=lambda *a:None)
    for j in range(1,k+1):
        for i,t in enumerate(tables2(j)):
            check(t,rng.choice(bg),j<=4 or i%19==0)
        print(j,c,flush=True)
    for i in range(randoms):
        t=ONE
        for _ in range(1+i%2):
            b=len(t)+1
            for j in range(b,b+rng.randrange(1,6)):
                t+=((rng.choice([0,1,*range(b,j)]),rng.choice([0,1,b] if j>b else [0,1])),)
        check(t,rng.choice(bg),i%6==0)
        if i%500==499:print(i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    import sys
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,2000)))
