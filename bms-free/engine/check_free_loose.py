"""Cross-check the two possible head weights, including colour projections."""
from collections import Counter
from itertools import product
from random import Random
import free_loose
from free_loose import solve,test,red,read_layer,fill
from free_open_nested import tree
from free_open_high import specialize
from free_open import E
from free_fan import o
from free_bms import expand,tables,parse,fmt
from check_free_split import answer
from free_solver import simple_red
from parents import standard
from free_words import selected

D=((0,0),(1,1),(2,2))


def flat(n):
    for t in product(*(tuple(product(range(i),range(3))) for i in range(3,n+1))):
        for f in (0,1):
            yield ((0,0),(f,0))+t


def check(p,d,deep):
    d['inputs']+=1
    if not (a:=test(p)):
        return
    d[a.route]+=1
    v=solve(p)
    x=red(p)
    assert standard(x)
    if v:
        assert standard(v) and v>=x
        d['solved']+=1
    b=answer(p)
    if b:
        assert x<=b,(fmt(p),fmt(x),fmt(b))
        if v:
            assert v==b,(fmt(p),a.route,fmt(b),fmt(v))
            d['old']+=1
        if y:=simple_red(p,b):
            assert y==x,(fmt(p),a.route,fmt(y),fmt(x))
            d['red']+=1
    if not deep:
        return
    if a.route=='light':
        t=tree(p,coloured=True,plain=True)
        c=read_layer(p,t,D)
        m=selected(c.word,lambda u:bool(p[1][0]) or u==0,2)
        assert o.read_standard(m)==specialize(a.projection,o.read_standard(D))
        d['change-base']+=1
    else:
        old=()
        for k in range(3):
            q=expand(p,k)
            if z:=answer(q):
                assert not v or z<v,(fmt(p),a.route,fmt(q),fmt(z),fmt(v))
                d['step']+=1
            t=test(q)
            if t and t.route=='light':
                y=red(q)
                assert old<=y<=x and (not a.projection or y<x)
                old=y
                d['step-red']+=1


if __name__=='__main__':
    free_loose.solve=lambda *args,**kw:None
    free_loose.red=lambda *args,**kw:None
    d=Counter()
    for p in tables(2,5):
        check(p,d,True)
    print('5',d,flush=True)
    r=Random(10001)
    for p in flat(6):
        if r.randrange(6)==1:
            check(p,d,d['inputs']%13==0)
    print('6',d,flush=True)
    for i in range(1700):
        n=r.randint(6,10)
        p=((0,0),(r.randrange(2),r.randrange(2)))+tuple(
            (r.randrange(j),r.choice((0,1,2,2,3))) for j in range(4,n+1))
        p=p[:2]+((r.randrange(3),r.randrange(3)),)+p[2:]
        check(p,d,i%5==0)
    print('OK',d)
