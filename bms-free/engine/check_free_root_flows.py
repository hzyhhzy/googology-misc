"""Compare all three projections with concrete packets and other solvers."""
from collections import Counter
from random import Random
from types import SimpleNamespace

from arithmetic import times,next_epsilon
from check_free_stable import tables2
from free_bms import expand,turn
from free_marker import divide,State,prefixes
from free_port import on,glue
from free_root_flows import *
import free_solver


rng=Random(246)
tally=Counter()
probes=list(map(parse,['00 10','00 10 10','00 11 10','00 11 22 10']))
bases=list(map(parse,['00','00 01','00 10','00 11','00 00 22','00 11 22 33 00']))


def check(t,deep):
    tally['inputs']+=1
    if len(t)<2 or t[1][0] or last(t)!=len(t):return
    base=rng.choice(bases) if deep else ONE
    x=free_solver.simple_red(base,free_solver.normalize(base,budget=0).answer)
    if not (v:=compute(t,x)):return
    assert v.check
    tally['accepted']+=1
    if v.h>v.x:tally['extra']+=1
    if v.reg.size.value>v.h:tally['size']+=1
    if product_bound(v.reg.gaps.value,v.x)>v.h:tally['payment']+=1
    if not deep:return
    d=rng.choice(probes)
    a=registers(t,d,True)
    b=tuple(prefixes(t,State(plus(d,ONE),d,log_head(d))))[-1].n
    e=next_epsilon(b)
    g=times(e,d)
    q=tuple(prefixes(t,State(g,d,log_head(g))))[-1]
    ref=(log_head(counts(t,d)[-1]),log_head(divide(q.n,e)),log_head(b))
    assert tuple(m.value for m in a)==ref,(fmt(t),fmt(d),a,ref,q)
    tally['exact']+=1
    if d<v.x:
        assert all(m.value<=u.value and (u.outer or m.value<u.value)
                   for m,u in zip(a,v.reg)),(fmt(t),fmt(d),a,v)
        tally['bounds']+=1
    p=glue(base,on(t))
    if not (prev:=free_solver.normalize(p[:-1],budget=0)):return
    z=solve(p,len(base)+1,x,prev.answer)
    assert z and z.n>=z.x and z.n>prev.answer
    for u,label in [(p,'existing'),(turn(p),'turn')]:
        if len(u)<=11 and (h:=free_solver.normalize(u,budget=0)):
            assert h.answer==z.n,(p,z,h,v,prev,u)
            tally[label]+=1
    for k in (1,2):
        u=expand(p,k)
        if len(u)<=13 and (h:=free_solver.normalize(u,budget=0)):
            assert h.answer<z.n,(p,z,h,v,prev,u)
            tally['terms']+=1


def run(width,randoms):
    free_solver.free_root_flows=SimpleNamespace(solve=lambda *a:None)
    for k in range(2,width+1):
        for i,t in enumerate(tables2(k)):
            check(t,k<5 or k==5 and i%3==0 or i%97==0)
        print(k,tally,flush=True)
    for s in ['00 01 22 30 10','00 00 02 22 32 02 10','00 00 22 32 10',
              '00 00 21 22 10']:
        check(parse(s),True)
    for i in range(randoms):
        t=ONE+((0,rng.randrange(2)),)
        t+=tuple((rng.choice([0,1,*range(j)]),rng.randrange(3)) for j in range(2,rng.randrange(3,11)))
        check(t,i%5==0)
        if i%2000==1999:print(i+1,tally,flush=True)
    print('OK',tally)


if __name__=='__main__':
    import sys
    run(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,3000)))
