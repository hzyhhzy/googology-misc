"""Check middle-link demotion after cuts, upper bounds, colours and exact limits."""
from collections import Counter
from random import Random
from functools import lru_cache
from free_bms import tables,fmt,expand,control
import free_passive as F
from free_solver import normalize,simple_red
from arithmetic import next_epsilon


@lru_cache(5000)
def answer(p):
    if v:=normalize(p,budget=0):
        return v.answer


def test(p,d,r,deep):
    d['inputs']+=1
    if not (a:=F.split(p)):
        return
    q=F.orient(p)
    d['fits']+=1
    n=answer(q[:a])
    x=simple_red(q[:a],n) if n else None
    y=next_epsilon(x,3) if x else None
    if y and (w:=answer(p)):
        if n<y:
            assert y==w,(fmt(p),fmt(y),fmt(w))
            d['old']+=1
        if z:=simple_red(p,w):
            assert x==z,(fmt(p),fmt(x),fmt(z))
            d['red']+=1
    for k in (0,1,3):
        t=expand(q,k)
        z=F.selected(t,a)
        assert F.admissible(z,a)
        if deep and n and x:
            for u in set((t,z)):
                if v:=answer(u):
                    assert n<v<max(n,y) or n>=y,(fmt(q),fmt(u),fmt(v),fmt(y))
                    d['bound']+=1
                    if w:=simple_red(u,v):
                        assert w==x,(fmt(q),fmt(u),fmt(w),fmt(x))
                        d['term-red']+=1
            if z!=t and answer(z) and answer(t):
                assert answer(z)==answer(t)
                d['same']+=1
        if t==z:
            continue
        # Edge origins determine which middle pointers may be lowered.
        tags=tuple(g>a for f,g,h in t)
        for j in range(22):
            if not t or len(t)>90:
                break
            expect=tuple((g,0,h) if k else c for c,k in zip(t,tags) for f,g,h in (c,))
            assert z==expect,(p,t,tags,z)
            for i,(f,g,h) in enumerate(t):
                if tags[i]:
                    assert g and f==t[g-1][0] and not any(w==g for u,v,w in t)
                elif g:
                    assert not tags[g-1]
            d['steps']+=1
            m=control(t[-1])
            u=t[-1][m-1] if m else len(t)
            k=r.choice([0,1,1,2]) if m else 0
            if k:
                seg=(tags[-1] if m==3 else tags[u-1],)+tags[u:-1]
                tags=tags[:-1]+seg*k
            else:
                tags=tags[:-1]
            t,z=expand(t,k),expand(z,k)


def generated(r):
    a=r.randrange(2,6)
    p=[(0,0,0)]
    for i in range(1,a-1):
        p.append((r.randrange(i+1),r.choice([0]+list(range(2,i+1))),r.randrange(i+1)))
    p.append((r.randrange(a),0,1))
    p.append((0,r.choice([a,a,0]),1))
    links=[a+1]
    for j in range(r.randrange(4)):
        v=r.choice([0,1])
        if r.randrange(3)==0:
            p.append((0,r.choice([0,a]),v))
        else:
            p.append((r.choice(links),0,v))
            links.append(len(p))
    p.append(r.choice([(0,a+1,a+1),(r.choice(links),0,a+1)]))
    return tuple(p)


if __name__=='__main__':
    F.routes=lambda *args: ()
    d=Counter()
    r=Random(238)
    for p in tables(3,4):
        test(p,d,r,True)
    print(d,flush=True)
    for j in range(1700):
        p=generated(r)
        test(p,d,r,j%20==0)
    print("OK",d)
