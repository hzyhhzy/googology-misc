"""Multi-layer low-address projection versus previous solvers and terms."""
from collections import Counter
from random import Random
from types import SimpleNamespace

import free_solver
import free_projection
from free_band import state as base
from free_bms import tables
from free_low_layers import *
from free_solver import normalize,simple_red
from free_activity import term
from free_projection import projection as prior

c=Counter()
rng=Random(765)


def test(p,deep):
    sel=zeroes(p)|{1}
    q=state(p,sel-{1})
    if q:q=full(q)
    else:
        t=solve(p)
        if not t:return
        q=State(t,projection(p,frozenset({1})),None)
        c['bridge']+=1
    if deep or len(p)<=5:
        z=normalize(p,budget=0)
        if z:
            assert z.answer==q.n,(fmt(p),q,z)
            x=simple_red(p,q.n)
            if x:assert q.x==x,(fmt(p),q,z,x)
            c["priorN"]+=1
    elif u:=base(p):
        assert q==u,(fmt(p),u,q)
    choose=rng.choice([sel,frozenset(rng.sample(list(sel),rng.randint(1,len(sel)))),
                       frozenset([rng.choice(list(sel))])])
    for s in ({sel,choose}|({frozenset([i]) for i in sel} if deep else set())):
        c["all"]+=1
        v=projection(p,s)
        assert v and v<=q.n,(fmt(p),s,v,q)
        if s==sel:assert v==q.n,(fmt(p),s,v,q)
        if s=={1}:assert v==q.x,(fmt(p),s,v,q)
        if (len(p)<=5 or deep) and s!={1} and (u:=prior(p,s)) is not None:
            assert v==u,(fmt(p),s,v,u,q)
            c['prior']+=1
        if deep and any(p[-1]):
            for j in [1,2]:
                u,m=term(p,j,s)
                if (a:=projection(u,m)) is None:a=prior(u,m)
                if a is not None:
                    assert (a<v if last(p,s)==len(p) else a==v),(fmt(p),s,v,fmt(u),m,a)
                    c['terms']+=1


def run(k,tests):
    free_solver.free_low_layers=SimpleNamespace(auto=lambda *args:None)
    free_projection.layered_low=lambda *args:None
    for n in range(1,k+1):
        for i,p in enumerate(tables(2,n)):
            try:test(p,n<=4 or n==5 and i%11==0 or i%253==0)
            except Exception:
                print('FAIL',fmt(p),flush=True)
                raise
        print(n,c,flush=True)
    for i in range(tests):
        p=tuple((rng.randrange(j),0) for j in range(1,rng.randrange(1,5))) if i%5==0 else ()
        s=len(p)+1
        p+=((rng.randrange(s),0),)
        for j in range(1,rng.randrange(2,4)):
            b=len(p)+1
            t=b+rng.randrange(3)
            for v in range(rng.randrange(1,6)):
                p+=((rng.choice([0,*range(s+1),*range(b,b+v)]),
                     rng.choice([0,s]+([t] if b+v>t else []))),)
        try:test(p,i%10==0)
        except Exception:
            print('FAIL',fmt(p),flush=True)
            raise
        if i%500==499:print(i,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*(map(int,argv[1:]) if len(argv)>1 else (5,6000)))
