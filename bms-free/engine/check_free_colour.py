"""Marked-low projections, changing the base, and checks against other algorithms."""
from collections import Counter
from random import Random
from itertools import product
from arithmetic import next_epsilon,log_head,exp_omega
from free_bms import parse,fmt,expand,tables
from free_colour import tree,red,projection,calculate,E,high,group
from free_open_high import lift
from free_open_balanced import solve
from free_activity import last
from check_free_open import answer,actual
from free_solver import simple_red
from free_fan import o
import free_colour


def lower_test(p,e):
    """Reattach the selected slots to a new origin; remaining ranks are independent."""
    out=[(0,0)]
    addr=[0,1]
    for f,g in p[1:]:
        j=len(out)
        addr.append(j+1)
        out.append((addr[f],addr[g] if g!=1 else 0))
        if g==1:
            out.extend(tuple(a+j if a else 0 for a in c) for c in e[1:])
    return tuple(out)


def check(p,d,deep):
    t=tree(p,coloured=True)
    if not t:
        return
    d['parsed']+=1
    x=red(p)
    if x is None:
        return
    d['solved']+=1
    if all(f for f,g in p[1:]):
        assert x==solve(p),(fmt(p),x,solve(p))
        d['pos']+=1
    prev=red(p[:-1]) if len(p)>2 else p[:1]
    if prev:
        assert (x>prev)==(last(p)==len(p)) and x>=prev,(fmt(p),x,prev,last(p))
        d['support']+=1
    if not deep:
        return
    if z:=answer(p):
        assert x<=z,(fmt(p),x,z)
        d['upper']+=1
        if (s:=simple_red(p,z)):
            assert s==x,(fmt(p),x,s)
            d['compare']+=1
    b=projection(p)
    e=next_epsilon(E)
    y=projection(p,d=e)
    assert lift(o.read_standard(y),o.read_standard(e))==lift(o.read_standard(b)),(p,b,y)
    d['base']+=1
    if not t.children and all(g in (0,1,2) for f,g in p):
        assert projection(p[:1]+((0,1),)+p[2:])<=projection(p[:1]+((1,1),)+p[2:])
    if len(p)<=5:
        z=lower_test(p,E)
        if a:=answer(z):
            if r:=simple_red(z,a):
                assert log_head(r)==b,(fmt(p),fmt(z),r,b)
                d['ground']+=1
    for k in range(3):
        if v:=red(expand(p,k)):
            assert v<=x,(fmt(p),k,x,v)
            if last(p)<len(p):
                assert v==x
            d['term']+=1


if __name__=='__main__':
    free_colour.red=lambda *args,**kw:None
    d=Counter()
    for n in range(2,7):
        for a in (0,1):
            for v in product(*(tuple(product(range(i),range(i if n<=5 else 3))) for i in range(3,n+1))):
                p=((0,0),(a,1))+v
                check(p,d,n<6 or d['parsed']%37==0)
        print(n,d,flush=True)
    r=Random(2054)
    for _ in range(1800):
        u=r.randint(3,5)
        j=u+r.randint(1,3)
        n=j+r.randint(0,3)
        q=[(0,0),(r.randrange(2),1)]
        for i in range(3,u):
            q.append((r.randrange(i),r.randrange(3)))
        q.append((r.randrange(u),1))
        for i in range(u+1,j+1):
            q.append((r.choice([0,1]+list(range(u,i))),u if i==j else r.choice([0,1,u])))
        for i in range(j+1,n+1):
            q.append((r.choice(list(range(u))+list(range(j+1,i))),r.randrange(3)))
        check(tuple(q),d,True)
    print('OK',d)
