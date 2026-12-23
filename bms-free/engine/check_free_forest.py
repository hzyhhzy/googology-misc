"""Test nested fan weights, prefix dependence, true terms and neutral shifts."""
from collections import Counter
from functools import lru_cache
from random import Random
from free_bms import tables, turn, expand, control, fmt, parse, marked
from free_solver import normalize, simple_red
from free_splice import state
from free_forest import tree, weight, red, value, o
from free_fan_length import solve as fan_solve
from free_lift import solve as lift_solve
from parents import standard


@lru_cache(15000)
def read(p):
    t=normalize(p,budget=0)
    return t.answer if t else None


def check(p,b,d,deep=False):
    t=tree(p,b)
    if not t:
        return
    a=p[:b-1]
    m=read(a)
    if m is None:
        return
    x=simple_red(a,m)
    if not x:
        return
    z=red(p,b,x)
    d['trees']+=1
    d['nested']+=bool(t.children)
    d['prefix']+=b>2
    if marked(p):
        d['marked']+=1
    s=value(p,b,m,x)
    if s:
        assert standard(s.n) and s.x==z and z<=s.n
        d['whole']+=1
    n=read(p)
    if n:
        assert z<=n and (not s or s.n==n),(fmt(p),t,fmt(z),s,n)
        d['length']+=1
        if w:=state(p,n,read):
            assert z==w.x and (not s or w.gamma==s.gamma),(fmt(p),t,s,z,w)
            d['state']+=1
        if y:=simple_red(p,n):
            assert z==y,(fmt(p),t,z,y)
            d['red']+=1
    if control(p[-1]):
        if y:=red(turn(p),b,x):
            assert y==z,(p,t,z,y)
            d['turns']+=1
    if deep and s:
        for i in range(3):
            q=expand(p,i)
            n=read(q)
            if n:
                assert n<s.n,(p,t,s,i,n)
                d['terms']+=1
                if y:=simple_red(q,n):
                    assert y<z,(p,t,s,i,y)
                    d['smaller']+=1


if __name__=='__main__':
    d=Counter()
    for n in range(2,7):
        for p in tables(2,n,((0,0),(1,1))):
            check(p,2,d,n<=5)
        print(n,d,flush=True)
    rng=Random(309001)
    seeds=[parse(t) for t in ('00','00 10','00 01','00 11','00 01 22','00 11 02',
                               '00 11 22','00 11 21 10','00 00 11','00 01 21 20')]
    for _ in range(1900):
        a=rng.choice(seeds)
        b=len(a)+1
        v=rng.randrange(1,7)
        p=a+((1,1),)
        u=b
        for j in range(b+1,b+v+1):
            f=rng.choice([0]+list(range(u,j)))
            g=rng.choice((0,1,u))
            p+=((f,g),)
            if g==1 and rng.randrange(3)==0:
                u=j
        check(p,b,d,len(p)<=7)
    print('OK',d)
