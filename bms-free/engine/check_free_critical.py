"""Verify the critical corrections against ordinary special cases and real cuts."""
from collections import Counter
from random import Random
from types import SimpleNamespace
import free_solver
from free_solver import normalize,simple_red
from free_critical import *
from free_bms import expand,turn
from free_single import red as single
from free_activity import last
from check_free_stable import tables2

c=Counter()


def check(p,extra=True,b=2):
    c['tried']+=1
    edge=boundary(p,b)
    if not edge or edge[1]!=BASE:return
    c['critical']+=1
    if b>2:c['prefix']+=1
    base=normalize(p[:b-1],budget=0).answer
    x=simple_red(p[:b-1],base)
    assert x
    a=red(p,b,x)
    assert standard(a)
    n=solve(p,b,base,x)
    c['length']+=bool(n)
    if y:=single(p,b,x):
        assert y==a
        c['single']+=1
    assert bool(profile(p,b)[-1][0])==(last(p)==len(p))
    j,tag,steps=trace(p,b)
    if not steps[0][4] and any(s[4] for s in steps):c['new']+=1
    if any(o.cmp(s[1],s[3])>0 for s in steps[1:]):c['later']+=1
    if not extra:return
    if old:=normalize(p,budget=0):
        c['old']+=1
        assert a<=old.answer
        if n:assert old.answer==n,(p,a,n,old)
        if y:=simple_red(p,old.answer):
            c['old X']+=1
            assert y==a,(p,a,y,old)
    for i in range(3):
        t=expand(p,i)
        if len(t)<b:continue
        if y:=red(t,b,x):
            c['terms']+=1
            assert y<=a,(p,a,i,t,y)
            if n and (u:=solve(t,b,base,x)):assert u<n
        elif len(t)<=9 and (r:=normalize(t,budget=0)):
            assert not n or r.answer<n,(p,i,t,n,r)
            if y:=simple_red(t,r.answer):assert y<=a
            c['other terms']+=1
    if p[-1][0] and (y:=red(turn(p),b,x)):
        assert y==a,(p,a,y)
        c['turn']+=1


def run():
    assert solve(parse("00 00 10 22 31 11"))==parse("00 11 21 11")
    assert solve(parse("00 10 22 31 20"))==parse("00 11 21 20")
    q=parse("00 00 22 32 42 51 00 72 10 80")
    assert events(q,2,6) and not events(q[:-1],2,6)
    assert solve(q)==parse("00 11 21 31 41 21 61 70")
    for k in range(4,7):
        for p in tables2(k):check(p)
        print(k,c,flush=True)
    assert c['critical']==2158
    r=Random(4384)
    for i in range(18000):
        p=parse(r.choice(('00','00','00','00','00 00','00 11','00 11 01','00 11 22 02')))
        b=len(p)+1
        p+=((r.randrange(2),0),)
        for _ in range(r.randrange(0,4)):
            p+=((r.randrange(2),r.choice([0,1,b])),)
        p+=((b,b),)
        for _ in range(r.randrange(4)):p+=((len(p),b),)
        p+=((len(p),1),)
        j=len(p)
        for _ in range(r.randrange(1,9)):
            f=r.choice([0,1,b]+list(range(j+1,len(p)+1)))
            p+=((f,r.choice([0,1,b])),)
        check(p,i%11==0,b)
        if i%3000==2999:print(i,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    free_solver.free_critical=SimpleNamespace(solve=lambda *a:None,red=lambda *a:None)
    run()
