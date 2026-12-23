"""Independent paths and actual expansions for the finite register scan."""
from collections import Counter
from random import Random
from free_bms import *
from free_scan import normalize
from free_peak import peak, normalize as pk
from free_box import bypass
from free_rows import compress
from free_unary import unary
from parents import standard


def check(p,st,deep=False):
    st["input"]+=1
    if (q:=normalize(p)) is None:
        return
    st["solved"]+=1
    assert standard(q)
    if unary(p) or peak(p):
        st['old']+=1
        assert q==pk(p),("peak",p,q,pk(p))
    else:
        st["multi"]+=1
        deep=True
    if (r:=compress(p))!=p and (v:=normalize(r)) is not None:
        assert v==q,('compressed',p,q,r,v)
    if deep:
        r=bypass(p)
        if r!=p and (v:=normalize(r)) is not None:
            assert v==q,('bypass',p,q,r,v)
    if control(p[-1]):
        assert (v:=normalize(turn(p)))==q,("turn",p,q,v)
        if deep:
            y=[normalize(expand(p,k)) for k in range(3)]
            assert None not in y and y[0]<y[1]<y[2]<q,("terms",p,q,y)
    else:
        assert q==normalize(p[:-1])+(p[-1],)


def random_multi(rng):
    # Depend on earlier columns with no high outgoing edges for safe cases.
    n=rng.randint(5,12)
    h=rng.randint(2,6)
    p=[]
    for i in range(n):
        k=rng.randint(0,min(i,h))
        if i<2:
            k=min(k,1)
        if rng.random()<0.25:
            k=min(k,1)
        c=[0]*h
        s=sorted(rng.sample(range(1,i+1),k))
        rows=sorted(rng.sample(range(h),k))
        for a,b in zip(rows,s):
            c[a]=b
        p.append(tuple(c))
    return tuple(p)


if __name__=='__main__':
    st=Counter()
    for h,n in [(2,5),(3,4),(4,3)]:
        for p in tables(h,n):
            check(p,st)
        print(h,n,st,flush=True)
    rng=Random(840238)
    for _ in range(4000):
        check(random_multi(rng),st,True)
    print('OK',st)
