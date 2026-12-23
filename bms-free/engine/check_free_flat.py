"""Exercise the two-colour packet computation at many lengths and both cutpoints."""
from itertools import product
from collections import Counter
from random import Random
from free_bms import parse, fmt, expand, turn, control, marked
from free_solver import normalize
from free_flat import *
from free_splice import clear
from free_forest import red, value


def check(p,d,compare=True):
    v=solve(p)
    r=visible(p)
    x=red(p)
    assert v.x==x and v.gamma==x and x<=v.n and standard(v.n),(p,v)
    if r==len(p):
        assert v==value(p)
        d['active']+=1
    elif any(g==2 for f,g in p[r:]):
        d['two']+=1
    else:
        d['simple']+=1
    d['inputs']+=1
    if compare:
        w=normalize(p,budget=1 if len(p)<=6 and p[-1][1]==2 and r<len(p) else 0)
        if w:
            assert w.answer==v.n,(fmt(p),fmt(w.answer),w.proof,fmt(v.n))
            d['matches']+=1
    if len(p)<=5 and any(g for f,g in p[r:]):
        alt=normalize(clear(p,r),budget=0)
        if alt:
            assert alt.answer==v.n,('clear',p,v,alt)
            d['cleared']+=1
    if not control(p[-1]):
        return
    q=turn(p)
    if flat(q):
        assert solve(q)==v,('turn',p,v,q,solve(q))
        d['turn']+=1
    for k in (0,1,2):
        q=expand(p,k)
        if flat(q):
            w=solve(q)
            assert w.n<v.n and w.x<=v.x,('term',p,v,k,w)
            d['terms']+=1


if __name__=='__main__':
    d=Counter()
    for n in range(2,7):
        for w in product(*(product([0]+list(range(2,i)),range(3)) for i in range(3,n+1))):
            check(((0,0),(1,1))+w,d)
        print(n,d,flush=True)
    rng=Random(881291)
    for j in range(5400):
        n=rng.randrange(6,14)
        r=rng.randrange(2,n)
        c=((0,0),(1,1))+tuple((rng.choice([0]+list(range(2,i))),rng.randrange(3))
                                for i in range(3,r+1))
        # Force a final visible step, then a separate suffix of arbitrary size.
        if r>2:
            c=c[:-1]+((2,rng.randrange(3)),)
        p=c+tuple((rng.choice([0]+list(range(r+1,i))),rng.randrange(3))
                  for i in range(r+1,n+1))
        check(p,d,j<300)
    print("OK",d)
