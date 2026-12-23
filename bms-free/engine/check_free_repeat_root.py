"""Check the open endpoints, private mark counts and successive root copies."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace
from arithmetic import next_epsilon,times
from free_repeat_root import *
from free_bms import expand,turn
from free_marker import counts,off,State
from free_port import on,glue
from free_band import state
import free_solver

rng=Random(7707)
c=Counter()
bases=list(map(parse,['00','00 00 22 10 00','00 01','00 11','00 10','00 00 22',
                      '00 11 22','00 11 22 33 00']))
probes=list(map(parse,['00 10','00 10 10','00 11 10','00 11 22 10']))


def check(t,a,deep):
    p=glue(a,on(t)+((2,0),))
    v=state(a) or State(a,a[:-1],log_head(a[:-1]))
    z=solve(p,len(a)+1,v.n,v.x)
    assert z and z.n>=z.x and standard(z.n)
    c['all']+=1
    q,g,m=limits(t,z.x)
    if q.value:
        c['tags']+=1
        c['fixed tags']+=q.outer
    if strict(q.exp())>z.x:c['large tags']+=1
    if strict(g)>z.x:c['large gaps']+=1
    if m.value>=z.x:c['large size']+=1
    if z.n>z.x:c['length']+=1
    for r in rng.sample(probes,2 if deep else 1):
        if r>=z.x:continue
        w=limits(t,r,True)
        assert all(y.value<=u.value and (u.outer or y.value<u.value)
                   for y,u in zip(w,(q,g,m))),(t,r,w,q,g,m)
        if w.tags.value:
            assert counts(t,r)[-1]==w.tags.exp().value,(t,r,w)
        c['exact']+=1
    if not deep:return
    if h:=free_solver.normalize(p,budget=0):
        assert h.answer==z.n,(p,z,h)
        c['old']+=1
    if len(p)<=10 and (h:=free_solver.normalize(turn(p),budget=0)):
        assert h.answer==z.n,(p,z,h)
        c['turn']+=1
    for j in range(3):
        d=next_epsilon(v.x)
        n=times(v.n,d)
        if q.value:
            v=off(t,State(n,d,log_head(n)))
            e=counts(t,d)[-1]
            assert e<=q.exp().value and (q.outer or e<q.exp().value)
        else:
            from free_fan_length import solve as fan
            u=tuple((f-1 if f else 0,g//2) for f,g in t[1:])
            v=State(plus(n,fan(u).n) if u else n,d,log_head(n))
        assert v.n<z.n and v.x<z.x,(p,j,z,v)
        c['terms']+=1
        if j==0 and (old:=free_solver.normalize(expand(p,j),budget=0)):
            assert old.answer==v.n,(p,j,v,old)
            c['first']+=1


def run(k,randoms):
    free_solver.free_repeat_root=SimpleNamespace(solve=lambda *a:None)
    for j in range(1,k+1):
        for i,t in enumerate(product(*(product([0]+list(range(2,h)),range(min(3,h))) for h in range(1,j+1)))):
            check(t,rng.choice(bases),j<=4 or i%5==0)
        print(j,c,flush=True)
    for i in range(randoms):
        t=ONE+((0,rng.randrange(2)),)
        t+=tuple((rng.choice([0,0,*range(2,j)]),rng.randrange(3)) for j in range(3,rng.randrange(4,12)))
        check(t,rng.choice(bases),i%15==0)
        if i%500==499:print(i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    import sys
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,3000)))
