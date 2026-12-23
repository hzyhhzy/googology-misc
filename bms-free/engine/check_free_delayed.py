"""Cross-check a unit head prepared by the first incoming high to 1."""
from collections import Counter
from itertools import product
from random import Random
from free_bms import expand,control,fmt
from arithmetic import next_epsilon
from free_colour import delayed,delayed_value,red,E
from free_positive import full
from free_open_high import lift
from free_outer_lift import solve,key
from free_fan import o
from free_solver import simple_red
from check_free_split import answer as old_answer
import free_colour,free_outer_lift


def answer(p):
    free_colour.delayed=free_outer_lift.delayed=reject
    try:
        a=old_answer(p)
        return a,simple_red(p,a) if a else None
    finally:
        free_colour.delayed=free_outer_lift.delayed=allow


def check(p,d,deep):
    if delayed(p):
        d['unit']+=1
        v=delayed_value(p)
        x=red(p)
        assert x and x<=red(full(p))
        if not deep:
            return
        e=next_epsilon(E)
        other=delayed_value(p,d=e)
        assert lift(o.read_standard(other),o.read_standard(e))==lift(o.read_standard(v)),p
        d['base']+=1
        t,y=answer(p)
        if t:
            assert x<=t and red(full(p))>=t,(fmt(p),x,t)
            if y:
                assert x==y,(fmt(p),fmt(x),fmt(y))
                d['red']+=1
            d['rank']+=1
        for k in range(3):
            q=expand(p,k)
            if y:=red(q):
                assert y<=x,(fmt(p),k,x,y)
                d['term']+=1
    elif a:=solve(p):
        assert a==solve(full(p))
        d['lift']+=1
        if not deep:
            return
        if t:=answer(p)[0]:
            assert a==t,(fmt(p),fmt(a),fmt(t))
            d['agree']+=1
        old=()
        for k in range(4):
            q=expand(p,k)
            lo=red(q)
            hi=red(full(q))
            assert lo and old<=lo<=hi<a,(fmt(p),k,lo,hi,a)
            assert o.cmp(lift(o.read_standard(delayed_value(full(q)))),key(p))<0
            d['limit-terms']+=1
            old=lo


if __name__=='__main__':
    allow=free_colour.delayed
    def reject(p,b=2):
        return False
    free_outer_lift.solve=lambda *a,**kw:None
    d=Counter()
    for n in range(4,7):
        for f in range(2):
            for t in product(*(tuple(product(range(j),range(3))) for j in range(3,n+1))):
                p=((0,0),(f,0))+t
                if delayed(p):
                    check(p,d,n<6 or d['unit']%5==0)
            for t in product(*(tuple(product(range(j),range(3))) for j in range(3,n))):
                p=((0,0),(f,0))+t
                if delayed(p):
                    for u in range(3,n):
                        for a in range(u,n):
                            check(p+((a,u),),d,True)
        print(n,d,flush=True)
    r=Random(83120)
    for i in range(1700):
        n=r.randint(5,10)
        h=r.randrange(3,n)
        p=((0,0),(r.randrange(2),0))
        p+=tuple((r.choice([0,1]+list(range(3,j))),r.choice((0,2))) for j in range(3,h))
        p+=((2,1),)+tuple((r.randrange(j),r.randrange(3)) for j in range(h+1,n))
        u=r.randint(3,n-1)
        check(p+((r.randint(u,n-1),u),),d,i%7==0)
        check(p,d,i%9==0)
    print('OK',d)
