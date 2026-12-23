"""Check the two-stage projection and the large-head equality."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace

from parents import standard
from free_activity import last
from free_bms import parse,expand,turn
from free_bounds import closure
from free_elevate import action,raise_seed
from free_forest import FIRST
from free_loose import fill
from free_pair import profile
from free_port import on,glue
from free_response import mark
from free_stratum import inner,lower,lower_table,exact,solve,ONE,o,index,cost
from free_stable import BASE
from check_free_single import build
import free_solver


c=Counter()
rng=Random(848)
backgrounds=list(map(parse,['00','00 11','00 10 00','00 01 20','00 00 22 10','00 11 22 30 40']))


def test(t,background=ONE,deep=False):
    c['tried']+=1
    w=lower(t)
    if not w:return
    c['lower']+=1
    if any(g>2 for f,g in t):c['nested']+=1
    u=exact(t)
    if u:
        assert u==w and mark(fill(t,2)).formal==mark(t).formal
        if mark(t).formal==FIRST:c['first']+=1
        else:c['beyond']+=1
        assert last(t)==len(t)
        if any(not f for f,g in t[1:]):c['exact holes']+=1
    if h:=action(t):
        v=o.read_standard(h.apply())
        assert o.cmp(w,index(v))<=0
        c['stable']+=1
    if not deep and not u:return
    b=len(background)+1
    p=glue(background,on(t))
    assert inner(p,b)==t
    n=free_solver.normalize(background,budget=0).answer
    x=free_solver.simple_red(background,n)
    lo=lower_table(t,x)
    if lo:assert standard(lo)
    if not lo:c['illegal']+=1
    a=solve(p,b,n,x)
    if a:
        assert a.x==lo and a.x<=a.n and standard(a.n)
        hi=free_solver.marked_nf(closure(p))
        assert a.n<=hi,(p,a,hi)
        c['upper']+=1
        if background!=ONE:c['background']+=1
        if max(g for f,g in t)>2:c['nested exact']+=1
        if t[-1][1]!=1:
            for j in range(3):
                q=expand(t,j)
                if len(q)>15:continue
                if z:=lower(q):
                    assert o.cmp(z,w)<0,(p,q,z,w)
                    c['inner terms']+=1
    if not deep:return
    if y:=free_solver.normalize(p,budget=0):
        assert not lo or lo<=y.answer,(p,lo,y)
        c['known']+=1
        if z:=free_solver.simple_red(p,y.answer):
            assert not lo or lo<=z,(p,lo,z)
            c['known X']+=1
        if a:
            assert a.n==y.answer,(p,a,y)
            c['known exact']+=1
    if a:
        for j in range(3):
            q=expand(p,j)
            if len(q)>12:continue
            if h:=free_solver.normalize(q,budget=0):
                assert h.answer<a.n,(p,q,a,h)
                c['terms']+=1
                if z:=free_solver.simple_red(q,h.answer):
                    assert z<a.x,(p,q,a,z)
                    c['red terms']+=1
        q=turn(p)
        if len(q)<=13 and (h:=free_solver.normalize(q,budget=0)):
            assert a.n==h.answer,(p,q,a,h)
            c['turn']+=1


def run(k,randoms):
    free_solver.free_stratum=SimpleNamespace(solve=lambda *a,**kw:None,red=lambda *a:None)
    free_solver.free_elevate_late=free_solver.free_stratum
    assert solve(parse('00 11 00 23 32 43')).n==parse('00 11 22 33')
    assert solve(parse('00 11 02 20 33 40')).n==parse('00 11 22 33 40')
    for j in range(1,k+1):
        for i,t in enumerate(product(*(product(range(s),range(s)) for s in range(1,j+1)))):
            test(t,ONE,j<5 or i%7==0)
        print(j,c,flush=True)
    for i in range(randoms):
        if i%2:
            t=build(rng,ONE+((rng.randrange(2),rng.randrange(2)),),2,rng.randrange(4,10))
            t=tuple((rng.randrange(2) if not f and j>1 else f,g) for j,(f,g) in enumerate(t,1))
        else:
            t=ONE+((rng.randrange(2),1),)+tuple((rng.randrange(j),rng.randrange(3)) for j in range(2,rng.randrange(3,9)))
        test(t,rng.choice(backgrounds),i%6==0)
        if (i+1)%1000==0:print(i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    import sys
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,4000)))
