"""Test the lifted action, its concrete realizations and true child tables."""
from collections import Counter
from random import Random
from types import SimpleNamespace
from itertools import product

from arithmetic import next_epsilon
from free_activity import last
from free_bms import parse,fmt,expand,turn
from free_elevate import inner,action,profile,play,o,ONE,red,solve,FIRST
from free_open_high import specialize,lift
from free_port import on,glue
from check_free_single import build
from parents import standard
import free_solver

c=Counter()
rng=Random(9101)
backgrounds=list(map(parse,['00','00 11','00 10 00','00 01 20','00 00 22 10','00 11 22 30 40']))


def test(t,background=ONE,deep=False):
    c['cases']+=1
    b=len(background)+1
    p=glue(background,on(t))
    assert inner(p,b)==t
    a=action(t)
    if not a:
        return
    c['eligible']+=1
    if any(g>2 for f,g in t):c['nested']+=1
    if any(o.level(v) for r,v,s in profile(t) or ()):c['high']+=1
    d=o.read_standard(next_epsilon(o.encode(a.raw),2))
    v=play(profile(t) or (),d)
    assert specialize(a.formal,d)==v and lift(v,d)==a.formal
    if a.raw==a.formal:raise AssertionError()
    c['special']+=1
    n=free_solver.normalize(background,budget=0).answer
    x=free_solver.simple_red(background,n)
    y=red(p,b,x)
    assert x<y and standard(y) and o.eps(o.read_standard(y))==o.read_standard(y)
    if y==o.encode(a.raw):c['stop']+=1
    def read(u):
        if h:=free_solver.normalize(u,budget=0):
            return h.answer
    answer=solve(p,b,n,x,read)
    if answer:
        assert answer.x==y and answer.n>=y and standard(answer.n)
        c['length']+=1
        if not all(f for f,g in t[1:]):
            c['length with holes']+=1
            if last(t)==len(t) and o.cmp(a.formal,FIRST)<0:c['small']+=1
    if not deep:
        return
    if z:=free_solver.normalize(p,budget=0):
        c['known']+=1
        assert y<=z.answer and (not answer or answer.n==z.answer),(p,x,y,answer,z)
        if k:=free_solver.simple_red(p,z.answer):
            assert y==k,(p,x,y,k,z)
            c['known X']+=1
    if all(f for f,g in t[1:]):
        q=p[:b-1]+((0,1),)+p[b:]
        h=solve(q,b,n,x)
        if z:=free_solver.normalize(q,budget=0):
            assert z.answer==h.n and h.x==x,(p,h,z)
            c['off']+=1
    for j in range(3):
        q=expand(p,j)
        if len(q)>13:continue
        if z:=free_solver.normalize(q,budget=0):
            c['terms']+=1
            assert not answer or answer.n>z.answer,(p,q,j,answer,z)
            if r:=free_solver.simple_red(q,z.answer):
                assert r<=y and ((r<y)==(last(p)==len(p))),(p,q,j,y,r)
                c['red terms']+=1
    if any(p[-1]):
        q=turn(p)
        if len(q)<=12 and (z:=free_solver.normalize(q,budget=0)):
            c['turn']+=1
            assert y<=z.answer and (not answer or answer.n==z.answer),(p,q,y,answer,z)
            if r:=free_solver.simple_red(q,z.answer):
                assert y==r,(p,q,y,r)


def run(k,randoms):
    free_solver.free_elevate=SimpleNamespace(red=lambda *a:None,solve=lambda *a,**kw:None,inner=inner)
    check=parse('00 11 20 33 43')
    assert red(check)==parse('00 11 21')
    assert not action(parse('00 11 22'))
    assert not inner(parse('00 11 21'))
    assert not inner(parse('00 11 12'))
    huge=on(parse('00 00 02 22 22 32 02 10'))
    assert not solve(huge,read=lambda t:free_solver.normalize(t,budget=0).answer)
    assert free_solver.normalize(huge,budget=0).answer>red(huge)
    for j in range(1,k+1):
        for i,t in enumerate(product(*(product(range(s),range(s)) for s in range(1,j+1)))):
            test(t,ONE,j<5 or i%7==0)
        print(j,c,flush=True)
    for i in range(randoms):
        t=build(rng,ONE+((rng.randrange(2),rng.randrange(2)),),2,rng.randrange(4,11))
        t=tuple((rng.randrange(2) if not f and j>1 else f,g) for j,(f,g) in enumerate(t,1))
        test(t,rng.choice(backgrounds),i%6==0)
        if (i+1)%1000==0:print(i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    import sys
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,4000)))
