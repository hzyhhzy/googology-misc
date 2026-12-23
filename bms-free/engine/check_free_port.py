"""Independent prefix data, signature and layered pulse checks."""
from collections import Counter
from itertools import product
from random import Random
from free_bms import parse,tables,marked,expand,fmt
from free_port import ONE,glue,on,key,phi,off,value
from free_pulses import solve
import free_port,free_pulses
from free_solver import simple_red
from free_fan import o
from check_free_split import answer
from parents import standard


def check(t,d,r):
    d['body']+=1
    if not marked(t):
        return
    d['marked']+=1
    q=on(t)
    signature=key(t)
    other=key(q)
    if signature:
        d['key']+=1
    if signature and other:
        d['both']+=1
    w=r.choice(['00','00 10','00 11','00 11 22','00 11 10','00 11 20 33','00 10 10'])
    for e in (t,q):
        if z:=key(e):
            seed=parse(w)
            a=value(glue(seed,e))
            y=phi(z,o.read_standard(seed))
            assert o.read_standard(a)==y,(fmt(seed),fmt(e),fmt(a),o.show(y))
            d['signed']+=1
    a=parse(r.choice(['00','00 01','00 11','00 10','00 11 01','00 01 22 10','00 11 22 03']))
    n=answer(a)
    if n and (x:=simple_red(a,n)):
        p=glue(a,ONE+((0,1),)+q[2:])
        s=off(t,n,x)
        assert standard(s.n) and s.x==x
        if b:=answer(p):
            assert b==s.n,(fmt(a),fmt(t),fmt(s.n),fmt(b))
            d['off']+=1
        if v:=solve(p,len(a)+1,n,x):
            assert v==s,(p,v,s)
            d['direct']+=1


def test(p,d):
    if not (q:=solve(p)):
        return
    d['pulse']+=1
    if v:=answer(p):
        assert q.n==v,(fmt(p),fmt(q.n),fmt(v))
        d['compare']+=1
        if x:=simple_red(p,v):
            assert x==q.x,(fmt(p),fmt(q.x),fmt(x))
            d['red']+=1
    for k in range(2):
        t=expand(p,k)
        if v:=answer(t):
            assert v<q.n,(fmt(p),fmt(q.n),fmt(t),fmt(v))
            d['term']+=1


if __name__=='__main__':
    free_pulses.solve=lambda *args,**kw:None
    free_port.solve=lambda *args,**kw:None
    d=Counter()
    r=Random(1029)
    for i in range(2,6):
        for s in product(*(tuple(product(range(1,j),range(j))) for j in range(2,i+1))):
            check(ONE+s,d,r)
        print(i,d,flush=True)
    for s in ['00 01 02 33','00 11 02 33','00 01 12 33','00 11 12 33','00 01 22 33','00 11 22 33']:
        for p in tables(2,6,parse(s)):
            test(p,d)
    print('OK',d)
