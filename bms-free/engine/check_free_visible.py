"""Verify interval visibility, high-column splits and tower evaluations."""
from __future__ import annotations
from collections import Counter
from random import Random
from free_bms import tables,marked
import free_visible as V
from free_visible import *
from free_solver import normalize
from parents import standard


def descent(p,q,w,k,d):
    assert eligible(q) and match(p,q,w),(p,q,w)
    if not p:
        return
    a,b,v,path=follow(p,q,w,k)
    d['descents']+=1
    d['extra-steps']+=len(path)
    assert a==expand(p,k)
    assert match(a,b,v)


def check_split(p,k,d):
    n=len(p)
    assert eligible(p)
    if (t:=p[-1][1]):
        q=split(p,{n})
        a,b,c=expand(p,k),expand(q,k),expand(p,2*k+1)
        w=n-t
        forward=list(range(t))
        back=list(range(t))
        for i in range(k+1):
            forward.extend(range(t+i*(w+1),n+i*(w+1)))
            back.extend(range(t+2*i*w,n+1+2*i*w))
        descent(a,b,forward,1,d)
        descent(b,c,back,1,d)
        d['last']+=1
    sites={j for j,(f,g) in enumerate(p[:-1],1) if g}
    a=expand(p,k)
    assert eligible(a)
    if sites:
        assert split(a)==expand(split(p,sites),k)
        d['commute']+=1


def check(p,d,r,quick=False):
    q=split(p)
    assert eligible(p) and private(q)
    d['eligible']+=1
    a=solve(p)
    assert standard(a)
    if marked(p):
        d['marked']+=1
        return
    if not quick:
        if t:=normalize(p,budget=0):
            assert a==t.answer,(fmt(p),fmt(a),t)
            d['old']+=1
    z=None
    for k in (0,1,3):
        check_split(p,k,d)
        v=expand(q,k)
        assert private(v),(fmt(p),fmt(q),fmt(v))
        f=private_value(v)
        assert f<a and (not control(p[-1]) or z is None or z<f),(fmt(p),k,fmt(f),fmt(a),z)
        z=f
        d['private-terms']+=1
        if not quick:
            x=solve(expand(p,k))
            assert x<a,(fmt(p),k,fmt(x),fmt(a))
            d['terms']+=1
    # A random source has arbitrary dropped high cells and shortened lows.
    u=[]
    for i,c in enumerate(p,1):
        targets=[0]+[b for b in range(1,i) if sees(p,b,i)]
        u.append((r.choice(targets),)+tuple(t if r.randrange(2) else 0 for t in c[1:]))
    a,b,w=tuple(u),p,list(range(len(p)+1))
    for _ in range(9):
        if not a or len(b)>52:
            break
        a,b,w,h=follow(a,b,w,r.randrange(3))
        d['random-steps']+=1
        d['extra-steps']+=len(h)


def generate(r,h,n):
    a=[]
    for i in range(1,n+1):
        f=r.randrange(i)
        options=[0]+[t for t in range(1,i) if t<=f<=reach(a,t,i)]
        a.append((f,)+tuple(r.choice(options) if r.randrange(3) else 0 for j in range(1,h)))
    return tuple(a)


if __name__=='__main__':
    d=Counter()
    r=Random(6572921)
    V.solve=lambda q:None
    for n in range(2,7):
        for p in tables(2,n):
            if eligible(p):
                check(p,d,r)
        print(n,d,flush=True)
    for _ in range(1100):
        p=generate(r,2,r.randrange(7,13))
        check(p,d,r,True)
    for _ in range(4000):
        p=generate(r,r.randrange(3,8),r.randrange(4,12))
        q=[]
        for i,c in enumerate(p,1):
            b=r.choice([0]+[t for t in range(1,i) if sees(p,t,i)])
            q.append((b,)+tuple(t if r.randrange(2) else 0 for t in c[1:]))
        descent(tuple(q),p,list(range(len(p)+1)),r.randrange(4),d)
    print('OK',d)
