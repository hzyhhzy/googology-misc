"""Finite checks for the higher split, ordinary bound and rooted limit rule."""
from collections import Counter
from random import Random
from itertools import product
from free_bms import tables, control
from free_cone import *
from free_bounds import contained
from ordinary_general import route, initialize
from parents import standard
from free_solver import normalize,marked_nf
import free_cone


def shortcut(p,q,a):
    """Every skipped vertex is outside the image. Delete higher edges there first."""
    assert len(a)==len(p) and all(x<y for x,y in zip((0,)+a,a))
    take=set(a)
    for c,i in zip(p,a):
        for j,t in enumerate(c):
            if not t:
                continue
            x=q[i-1][j]
            while x>a[t-1] and x not in take:
                x=q[x-1][j]
            assert x==a[t-1],(p,q,a,i,j,x)


def terminal(p,k):
    n=len(p)
    t=p[-1][-1]
    w=n-t
    assert t
    q=split(p,{n})
    b=expand(q,k)
    shortcut(expand(p,k),b,tuple(range(1,t))+tuple(
        t+j*(w+1)+d for j in range(k+1) for d in range(w)))
    shortcut(b,expand(p,2*k+1),tuple(range(1,t))+tuple(
        t+2*j*w+d for j in range(k+1) for d in range(w+1)))


def check(p,d,r,deep=False):
    d['tried']+=1
    if not cones(p):
        return
    d['cones']+=1
    if deep and any(h for f,g,h in p):
        q=peel(p)
        if marked(q) and (v:=normalize(p,budget=0)):
            assert v.answer==marked_nf(q),(p,v,q)
            d['other']+=1
        if not marked(p) and marked(q):
            d['reduced']+=1
    for _ in range(6):
        if not p or len(p)>75:
            break
        n=len(p)
        k=r.choice([0,1,2,3])
        s={i for i,c in enumerate(p[:-1],1) if c[2] and r.randrange(4)}
        q=split(p,s)
        a=expand(p,k)
        assert not a or cones(a),(p,a)
        d['child']+=1
        m=control(p[-1])
        if m:
            u=p[-1][m-1]
            w=n-u
            s.update({i+j*w for i in s if i>=u for j in range(1,k+1)})
        assert expand(q,k)==split(a,s),(p,q,s,k)
        if p[-1][-1]:
            terminal(q,k)
            d['both-directions']+=1
        p=a


def good(p):
    return all(h==1 and g in (1,f) and f and (f==1 or p[f-1][1]==1)
               for f,g,h in p[1:])


def trees(p,n,chain):
    if len(p)==n:
        yield p
        return
    for i,f in enumerate(chain):
        yield from trees(p+((f,1,1),),n,chain[:i+1]+(len(p)+1,))
        if f!=1:
            yield from trees(p+((f,f,1),),n,chain[:i+1])


def check_tree(p,d):
    initialize(p)
    assert good(p)
    d['tree']+=1
    q=p
    for z in route(p):
        assert z.s in (1,2) and z.a>1 and not z.separation and good(z.result)
        assert z.s==1 or z.v<z.x
        d['tree-move']+=1
        q=z.result
    assert q<BOUND and standard(q)


def check_root(p,d,fast=False):
    q,a=groups(p)
    assert marked(q) and q==peel(p)
    u=tree_upper(q,a)
    assert contained(q,u)
    initialize(u)
    assert good(u)
    if not fast and len(u)<24:
        check_tree(u,d)
        if len(q)<=14:
            assert marked_nf(q)<BOUND
    d['rooted']+=1
    for i in range(2,len(p)+1):
        m=1
        t=p[i-1][1]
        while t>1:
            t=p[t-1][1]
            m+=1
        v=(O,K)+(D,)*(m-1)
        assert standard(v) and (m==1 or expand(BOUND,m-2)==v)
        shortcut(split(v,{2}),q,(1,a[i])+tuple(range(a[i]+1,a[i]+2*m,2)))
        d['lower']+=1


if __name__=='__main__':
    import sys
    size=int(sys.argv[1]) if len(sys.argv)>1 else 2500
    r=Random(121222)
    # Disable the new answer rules for cross-checks.
    free_cone.reduce=lambda p:None
    free_cone.limit=lambda p:None
    d=Counter()
    for n in range(2,9):
        for p in trees((O,),n,(1,)):
            check_tree(p,d)
    print('trees',d,flush=True)
    for n in range(2,5):
        for p in tables(3,n):
            check(p,d,r,True)
    print('small',d,flush=True)
    for n in range(2,8):
        for y in product(*(range(1,i) for i in range(2,n+1))):
            p=(O,)+tuple((1,g,1) for g in y)
            check_root(p,d,n>5)
    for _ in range(size):
        n=r.randrange(2,20)
        p=(O,)+tuple((r.randrange(1,i),r.randrange(1,i),r.randrange(2))
                    for i in range(2,n+1))
        check(p,d,r)
        q=(O,)+tuple((1,r.randrange(1,i),1) for i in range(2,n+1))
        z=r.randrange(2,n+1)
        assert limit(q+((1,z,z),))==BOUND
        t=expand(q+((1,z,z),),r.randrange(4))
        check_root(t,d,True)
    print('OK',d)
