"""A terminal marker at 1 pointing to the first position of a repeated section."""
from collections import Counter
from random import Random
from itertools import product
from free_bms import tables,parse,fmt,expand
from free_solver import simple_red
from free_pulses import compile_word
from free_replay import solve,low,split
from check_free_split import answer
from parents import standard
import free_replay


def check(p,d,deep):
    d['input']+=1
    b=split(p)
    if not b:
        return
    a=p[:b-1]
    n=answer(a)
    if n and (x:=simple_red(a,n)):
        v=solve(p,n,x)
    else:
        v=None
    if n0:=answer(p[:-1]):
        m=low(p,n0,simple_red(p[:-1],n0))
        if m:
            assert v is None or m==v,(fmt(p),m,v)
            v=m
            d['low']+=1
    if not v:
        return
    d['solved']+=1
    assert standard(v.n) and standard(v.x) and v.x<=v.n
    if t:=answer(p):
        assert v.n==t,(fmt(p),fmt(v.n),fmt(t))
        d['old']+=1
        if y:=simple_red(p,t):
            assert v.x==y,(fmt(p),fmt(v.x),fmt(y))
            d['old-red']+=1
    if deep:
        z=()
        for k in (0,1,2):
            if r:=answer(expand(p,k)):
                assert z<r<v.n,(p,k,z,r,v)
                z=r
                d['term']+=1


if __name__=='__main__':
    free_replay.solve=free_replay.low=lambda *args,**kw:None
    d=Counter()
    for p in tables(2,4):
        for b in range(2,5):
            check(p+((b,1),),d,True)
    print('5',d,flush=True)
    r=Random(7003)
    for i in range(2400):
        n=r.randint(3,7)
        q=tuple((r.randrange(j),r.randrange(j)) for j in range(1,n+1))
        a=r.choice(('00','00 01','00 11','00 00 10','00 11 22'))
        x=parse(a)
        b=len(x)+1
        p=x+tuple(tuple(c+b-2 if c>=2 else c for c in v) for v in q[1:])
        check(p+((b,1),),d,i%11==1)
    print('random',d,flush=True)
    for s in ('00 01 22','00 11 22','00 01 22 33','00 11 02 33','00 11 12 33'):
        q=parse(s)
        for c in tables(2,len(q)+1,q):
            check(c+((2,1),),d,True)
    print('OK',d)
