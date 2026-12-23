from collections import Counter
from itertools import product
from random import Random
from free_bms import fmt,parse,expand,tables
from free_solver import simple_red
from free_positive import choices,full,solve
from free_colour import red
from arithmetic import log_head,exp_omega,times
from free_fan import o
from free_open_high import difference
from check_free_open import answer
import free_positive


def bound(p,b,n,x,d):
    if v:=solve(p,b,n,x):
        if a:=answer(p):
            assert a==v,(fmt(p),b,n,x,fmt(v),fmt(a))
            d['solved']+=1
    if any(not f for f,g in p[b-1:]):
        return
    if (v:=answer(p)) and (y:=simple_red(p,v)):
        theta=o.omega(difference(o.log(o.read_standard(x)),o.log(o.read_standard(y))))
        assert times(n,o.encode(theta))==v,(fmt(p),b,n,x,v,y,o.show(theta))
        d['verified']+=1


if __name__=='__main__':
    free_positive.solve=lambda *args,**kw:None
    free_positive.fill=lambda p:p
    d=Counter()
    r=Random(9557)
    for n in range(2,6):
        for p in tables(2,n):
            for gate in choices(p):
                q=gate.apply(p)
                d['gates']+=1
                if (a:=answer(p)) and (v:=answer(q)):
                    assert a==v,(fmt(p),gate,fmt(q),a,v)
                    d['fill']+=1
                for _ in range(2):
                    tail=((r.randrange(n+1),r.randrange(n+1)),)
                    if (a:=answer(p+tail)) and (v:=answer(q+tail)):
                        assert a==v,(fmt(p),gate,fmt(q),tail,a,v)
                        d['with-tail']+=1
        print(n,d,flush=True)
    for i in range(7000):
        b=r.randrange(2,6)
        j=r.randrange(b,b+5)
        a=tuple((r.randrange(k),r.randrange(k)) for k in range(1,b))
        if not (n:=answer(a)) or not (x:=simple_red(a,n)):
            continue
        p=list(a)
        for k in range(b,j+1):
            low=r.choice([1]+list(range(b,k)))
            high=r.choice([0,1]+list(range(b,k)))
            if i%2==0:
                high=1 if k==b else r.choice([0,1,b])
            p.append((low,high))
        bound(tuple(p),b,n,x,d)
        if b>2 and not i%3:
            p[b-1]=(0,1)
            bound(tuple(p),b,n,x,d)
    print('OK',d)
