"""Test colour transport, independent readers, and real terms with moved colours."""
from collections import Counter
from itertools import combinations
from random import Random
from free_projection import *
from free_bms import tables,expand
from free_activity import term
from free_box import ranges
from free_signal import project,visible,length
from parents import standard


def old(p,m):
    if not m:return ()
    if len(p[0])==2:
        if v:=project(p,m-{1}):
            return length(v) if 1 in m else v.state.n
        if (v:=visible(p,m)) is not None:return v
    return scanned(p,m)


def check(p,m,d,deep):
    d['queries']+=1
    b=projection(p,m)
    if (a:=old(p,m)) is not None:
        assert a==b,(p,m,a,b)
        d['baseline']+=1
    if (u:=local(p,m)) is not None:
        assert u==b,(p,m,b,u)
        d['local']+=1
    if b is None:return
    assert standard(b)
    d['read']+=1
    if len(p[0])==2:
        if len(m)>1 and (v:=increments(p,m)) is not None:
            assert v==b,(p,m,b,v)
            d['increments']+=1
        if deep and any(p[-1]):
            for k in (1,2):
                q,t=term(p,k,m)
                if len(q)>13:continue
                if (v:=count(q,t)) is not None:
                    assert v<=b and (v<b)==(last(p,m)==len(p)),(p,m,b,k,q,t,v)
                    d['terms']+=1
    if not deep:return
    for i,j in ranges(p):
        q,t=transport(Box(p,i,j),m)
        if (v:=old(q,t)) is not None:
            assert v==b,(p,m,b,i,j,q,t,v)
            d['boxes']+=1
    if len(p[0])==2:
        for op in choices(p):
            if op.start in m:continue
            q=op.apply(p)
            if (v:=old(q,m)) is not None:
                assert v==b,(p,m,q,b,v)
                d['fills']+=1


def main(width,trials):
    d=Counter()
    r=Random(76134)
    for n in range(1,width+1):
        for j,p in enumerate(tables(2,n)):
            o=frozenset(i for i,c in enumerate(p,1) if not c[0])
            for m in {frozenset([1]),o,frozenset(i for i in o if r.randrange(2)),o-{1}}:
                check(p,m,d,n<=4 or j%23==0)
        print('width',n,d,flush=True)
    for k in range(trials):
        h=r.randrange(2,6)
        p=tuple(tuple(r.randrange(i) for _ in range(h)) for i in range(1,r.randrange(3,10)))
        if k%2:
            p=tuple((c[0],)+tuple(v if not r.randrange(3) or v==c[0] else 0 for v in c[1:])
                    for c in p)
        m=frozenset(i for i,c in enumerate(p,1) if not c[0] and r.randrange(4))
        check(p,m,d,k%3==0)
    print('OK',d)


if __name__=='__main__':
    import sys
    main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,3000)))
