"""Independent activity, reachable cuts, word supports and ordinal differences."""
from collections import Counter
from random import Random

from free_activity import scan as twoscan
from free_bms import control,expand,fmt,tables
from free_frontier import diff,earliest,join,origins,paths,scan,trace,trim

rng=Random(74863982)
c=Counter()


def replay(p,route,a,r,b):
    widths,shift=trace(p,route,b)
    q=p[:widths[0]]
    for n in widths[1:]:
        q=expand(q,1,limit=n)
        assert len(q)==n
    assert len(q)==b+shift
    for i in range(a,b+1):
        for j,x in enumerate(p[i-1],1):
            if i==a and j<r:continue
            assert q[i-1+shift][j-1]==(x+shift if x>=a else x)
    c['paths']+=1


def check(p,deep=False):
    n=len(p)
    if len(p[0])==2:
        for i,(f,g) in enumerate(p,1):
            if f:continue
            assert tuple(twoscan(p,(i,)))==tuple(scan(p,(i,))),fmt(p)
            c['two-row']+=1
    a=origins(p,n-1)
    c['tables']+=1
    if any(p[-1]):
        m=control(p[-1]);u=p[-1][m-1]
        q=expand(p,1)
        aa=origins(q,n-1)
        lab=tuple(range(n))+((n if m>1 else u),)+tuple(range(u+1,n))
        assert a==frozenset(lab[j] for j in aa),fmt(p)
        c['term']+=1
    b=rng.randrange(1,n)
    r,s=trim(p,b)
    assert len(s)-len(r)==n-b
    assert frozenset(j+n-len(s) for j in origins(s,len(r)))==origins(p,b)
    route=paths(p,b)
    assert earliest(p,b)==min(route,default=(b+1,1))
    if not deep:return
    for (v,j),path in route.items():replay(p,path,v,j,b)
    if n>7:return
    from free_solver import normalize
    def read(t):
        v=normalize(t,budget=0)
        if v is not None:return v.answer
    if (v:=read(p)) and (q:=join(p,read)):
        assert v==q[0],(fmt(p),q,fmt(v))
        c['rank']+=1
    if (v:=read(p)) and (w:=read(p[:b])) and (x:=read(r)) is not None and (y:=read(s)):
        assert diff(w,v)==diff(x,y),fmt(p)
        c['differences']+=1


def run(full):
    import free_solver
    from types import SimpleNamespace
    free_solver.free_frontier=SimpleNamespace(join=lambda *a:None)
    free_solver.free_eventual=SimpleNamespace(solve=lambda *a:None)
    for h,n in ([(2,6),(3,4),(4,4)] if full else [(2,5),(3,4),(4,3)]):
        for i,p in enumerate(tables(h,n)):check(p,i%317==0)
        print(h,n,c,flush=True)
    for i in range(30000 if full else 2000):
        h=rng.randrange(3,10);n=rng.randrange(2,14)
        p=tuple(tuple(rng.randrange(j+1) if rng.randrange(4)>1 else 0
                      for r in range(h)) for j in range(n))
        check(p,i%29==0 and n>7)
    print('OK',c)


if __name__=='__main__':
    import sys
    run('--full' in sys.argv)
