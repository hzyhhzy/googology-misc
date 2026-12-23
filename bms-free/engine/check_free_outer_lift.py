from collections import Counter
from itertools import product
from random import Random
from free_bms import fmt,parse,expand
from free_outer_lift import key,trial,solve,SECOND
from free_open_high import lift
from free_open import E
from free_fan import o
from free_colour import red,projection
from free_positive import full
from parents import standard
from check_free_open import answer
import free_outer_lift


def inputs(n):
    for a in (0,1):
        for t in product(*(tuple(product(range(i),range(3))) for i in range(3,n))):
            for u in range(3,n):
                for f in range(u,n):
                    yield ((0,0),(a,1))+t+((f,u),)


def check(p,d,deep):
    d['input']+=1
    t=trial(p)
    if not t:
        return
    d['trial']+=1
    if not (a:=solve(p)):
        return
    d['solved']+=1
    d['lambda-'+str(o.level(t.bound))]+=1
    assert standard(a) and a==solve(full(p))
    if y:=answer(p):
        assert y==a,(fmt(p),fmt(a),fmt(y))
        d['agree']+=1
    if not deep:
        return
    old=()
    for k in range(3):
        q=expand(p,k)
        v=projection(full(q))
        assert v
        assert o.cmp(lift(o.read_standard(v)),key(p))<0,(fmt(p),v,key(p))
        x=red(q)
        z=red(full(q))
        assert old<=x<=z<a,(fmt(p),fmt(q),fmt(old),fmt(x),fmt(z),fmt(a))
        old=x
        d['term-bounds']+=1
        if r:=answer(q):
            assert x<=r<=z
            d['term-rank']+=1


if __name__=='__main__':
    free_outer_lift.solve=lambda *args,**kw:None
    d=Counter()
    for n in range(4,7):
        for p in inputs(n):
            check(p,d,n<6 or d['input']%7==0)
        print(n,d,flush=True)
    r=Random(7821)
    for i in range(1500):
        n=r.randint(7,10)
        u=r.randint(3,n-1)
        p=((0,0),(r.randrange(2),1))+tuple((r.randrange(j),r.randrange(3)) for j in range(3,n))
        p+=((r.randrange(u,n),u),)
        check(p,d,i%23==0)
    print('OK',d)
