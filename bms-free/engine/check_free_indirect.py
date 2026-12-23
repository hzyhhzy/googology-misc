"""Allow low zeroes and an arbitrary gap between inner targets."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace
import free_solver
from check_free_after_mark import bases
from free_band import state
from free_bms import expand,turn
from free_indirect import *
from free_delayed_root import SECOND
from parents import diagonal
from free_port import glue


rng=Random(37438)
c=Counter()


def check(p,b,a,deep):
    if not all(any(g==k for f,g in p) for k in (2,b)):return
    c['all']+=1
    s=state(a)
    q=glue(a,p)
    t=profile(p,b)
    y=red(p,b,s.x)
    v=solve(p,b,s.n,s.x)
    if t:
        c['stable']+=1
        if t.guarded:c['guard']+=1
        if t.guarded and o.cmp(t.weight,FIRST)<0:assert t.erased
    if not y:return
    assert standard(y)
    c['x']+=1
    if o.level(count(p,b))<2:
        c['erase']+=1
        assert y==low_red(erase(p),b,s.x),(fmt(q),t,b)
    if v:
        c['n']+=1
        if not all(f for f,g in p[1:]):c['zero']+=1
        if b>3:c['remote']+=1
        if o.eps(t.weight)==FIRST:c['first']+=1
        assert v.x==y and standard(v.n)
    if not deep:return
    if a!=ONE:c['prefix']+=1
    if c['x']%2==0:
        assert count(p,b)==count(p,b,SECOND,diagonal(2,4))
        c['lift']+=1
    def match(q,eq):
        if len(q)>13:return
        if r:=free_solver.normalize(q,budget=0):
            if v:
                if eq:assert v.n==r.answer,(fmt(q),v,r)
                else:assert v.n>r.answer,(fmt(p),fmt(q),v,r)
                c['prior' if eq else 'terms']+=1
            if x:=free_solver.simple_red(q,r.answer):
                if eq:assert x==y,(fmt(p),fmt(q),t,fmt(x),fmt(y))
                else:assert x<=y,(fmt(p),fmt(q),t,fmt(x),fmt(y))
                c['red' if eq else 'term-x']+=1
    match(q,True)
    if any(q[-1]):
        if v:match(turn(q),True)
        for j in (1,2):match(expand(q,j),False)


def run(width,trials):
    free_solver.free_indirect=SimpleNamespace(auto=lambda *a:None)
    for n in range(4,width+1):
        for b in range(3,n):
            for j,t in enumerate(product(*(product((0,*range(2,i)),[0,1,2]+([b] if i>b else []))
                                         for i in range(3,n+1)))):
                for g in (0,1):
                    check(ONE+((1,g),)+t,b,ONE,n<=5 or n==6 and j%13==0 or j%713==0)
            print(n,b,c,flush=True)
    for j in range(trials):
        n=rng.randrange(5,13)
        b=rng.randrange(3,n)
        p=ONE+((1,rng.randrange(2)),)
        for i in range(3,n+1):
            p+=((rng.choice([0,0,*range(2,i)]),rng.choice([0,1,2]+([b,b] if i>b else []))),)
        check(p,b,rng.choice(bases),j%7==0)
        if j%1000==999:print(j+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*(map(int,argv[1:]) if len(argv)>1 else (6,4000)))
