from collections import Counter
from itertools import product
from free_bms import Row,fmt,expand,control
from free_open import E,sector,solve,formal,inactive,regularize,finish
from free_fan import o
from free_solver import normalize
from parents import standard
from check_free_split import answer


def inputs(n):
    for p in product(*(tuple(product(range(1,i),range(3))) for i in range(3,n+1))):
        yield ((0,0),(1,1))+p


def actual(p,d):
    q=[]
    pos=[0,0]
    for f,g in p[1:]:
        u=len(q)
        pos.append(u+1)
        if g==1:
            q.append((pos[f],0))
            q.extend(tuple(x+u if x else 0 for x in c) for c in d[1:])
        else:
            q.append((pos[f],pos[g]))
    return tuple(q)


def check(p,d,deep):
    d['inputs']+=1
    if not (a:=solve(p)):
        return
    d['solved']+=1
    assert standard(a)
    v=answer(p)
    if v:
        assert v==a,(fmt(p),fmt(a),fmt(v))
        d['agree']+=1
    if not deep:
        return
    for c in (E,((0,0),(1,1),(1,1))):
        z=actual(p,c)
        t=answer(z)
        if t:
            n=formal(sector(p),c).n
            assert t==n,(fmt(p),fmt(z),fmt(t),fmt(n))
            d['ground']+=1
    for k in range(3):
        q=expand(p,k)
        if (v:=answer(q)):
            assert v<a,(fmt(p),a,q,v)
            d['steps']+=1


if __name__=='__main__':
    d=Counter()
    for n in range(2,7):
        for p in inputs(n):
            check(p,d,n<=5)
        print(n,d,flush=True)
    print('OK',d)
