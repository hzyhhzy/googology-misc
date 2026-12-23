"""Check the last large pulse, the direct opening, terms and previous formulas."""
from collections import Counter
from random import Random
from types import SimpleNamespace
import free_solver
from free_solver import normalize,simple_red
from free_late import *
from free_forest import FIRST
from free_activity import last
from free_single import layer
from free_response import packet
from free_bms import turn,expand
from check_free_stable import tables2


c=Counter()


def check(p,b=2,extra=False):
    c['tried']+=1
    edge=boundary(p,b)
    if not extra and (not edge or edge[1]==BASE):
        return
    if extra:
        w=layer(p,Tree(b,len(p),())).local
        assert (o.cmp(w,FIRST)>=0)==bool(profile(p,b))
    if not profile(p,b):
        return
    j,d=edge
    c['late']+=1
    if j<len(p):c['later']+=1
    if p[b-1][0]==0:c['empty']+=1
    if b>2:c['prefix']+=1
    if sum(f==1 for f,g in p[b-1:])>1:c['multiple']+=1
    seed=p[:j]
    u=Tree(b,j,())
    z=layer(seed,u)
    c['J' if z.local==FIRST else 'above']+=1
    if z.local==FIRST:
        assert p[j-1][1]==b
    assert z.local==z.exact
    a=counts(seed,u)
    assert bool(a.raw)==any(f==1 for f,g in seed[b-1:])
    if a.raw:
        assert a==Count(z.raw,z.local)
    n=normalize(p[:b-1],budget=0).answer
    x=simple_red(p[:b-1],n)
    assert x
    y=red(p,b,x)
    assert standard(y) and x<=y
    assert bool(profile(p,b)[-1][0])==(last(p)==len(p))
    t=solve(p,b,n,x)
    if t:
        c['total']+=1
        if j<len(p):c['later N']+=1
    if not extra:return
    for weight in ONE,BASE:
        v=packet(seed,u,weight)
        assert v.state.x==(o.encode(z.raw) if weight==ONE else d)
        if any(f==1 for f,g in seed[b:]):
            assert v.state.x==v.state.n
            assert v.state.gamma==v.state.x
        else:
            assert not v.state.n
    c['seed checks']+=1
    if old:=normalize(p,budget=0):
        assert old.answer>=y
        if t:
            assert old.answer==t,(p,t,old)
        if a:=simple_red(p,old.answer):
            assert a==y,(p,y,a,old)
            c['old X']+=1
        c['old']+=1
    if p[-1][1]==1:
        return
    for i in range(3):
        q=expand(p,i)
        if r:=red(q,b,x):
            assert r<=y,(p,q,y,r)
            if t and (s:=solve(q,b,n,x)):
                assert s<t
            c['terms']+=1
    if p[-1][0] and (r:=red(turn(p),b,x)):
        assert r==y,(p,y,r)
        c['turn']+=1


def run():
    for k in range(3,7):
        for i,p in enumerate(tables2(k)):
            check(p,extra=k<=5 or i%13==0)
        print(k,c,flush=True)
    r=Random(247)
    for i in range(8000):
        a=parse(r.choice(('00','00','00','00 00','00 11','00 11 01','00 11 22 02')))
        b=len(a)+1
        p=a+((r.randrange(2),r.randrange(2)),)
        if r.randrange(3):
            p+=((b,b),(b+1,1))
        p+=((r.choice((b,b+1)) if len(p)>b else b,b),)
        j=len(p)
        for _ in range(r.randrange(1,8)):
            f=r.choice([0,1,1,b,b]+list(range(j+1,len(p)+1)))
            p+=((f,r.choice([0,1,b])),)
        check(p,b,i%4==0)
    assert solve(parse("00 00 22 31 12 22 12 20"))==parse("00 11 22 20 20")
    print("OK",c)


if __name__=='__main__':
    free_solver.free_late=SimpleNamespace(solve=lambda *a:None,red=lambda *a:None)
    run()
