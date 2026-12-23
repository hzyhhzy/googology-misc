"""Independent comparisons for the relative epsilon test."""
from __future__ import annotations
from collections import Counter
from random import Random
from sys import argv
from free_bms import tables,expand,fmt,parse
from free_solver import normalize,simple_red
from free_projection import projection
from free_threshold import admissible,opening,join,compare,total,step
from parents import diagonal
from arithmetic import next_epsilon,log_head,head
from free_frontier import diff

c=Counter()
rng=Random(481919)


def check(p,depth=0):
    if not admissible(p):return
    c["p"]+=1
    a=normalize(p,budget=0)
    x=simple_red(p,a.answer) if a else projection(p,{1})
    if not x:return
    for b in sorted({1,len(p)-1,rng.randrange(1,len(p))}):
        start=normalize(p[:b],budget=0)
        if not start or not (x0:=simple_red(p[:b],start.answer)):continue
        e=next_epsilon(x0)
        c["boundaries"]+=1
        if b==len(p)-1 and len(p[0])==2:
            if x0<x and p[-1]!=(1,0):
                w=diff(log_head(x0),log_head(x))
                assert w>diagonal(2,1) and w==head(w)
                c["principal"]+=1
            if t:=step(p,x0,projection):
                assert x>=t.floor,(p,x0,x,t)
                c["floor"]+=1
                if t.answer:
                    assert x==t.answer,(p,x0,x,t)
                    c["last"]+=1
                if t.changes:
                    assert x==log_head(x) and x>x0
                    c["epsilon"]+=1
        if len(e)>10:continue
        t=opening(p,e)
        assert t.part(b)==opening(p[:b],e).part(-1)
        k=join(t,b,projection)
        if k is None:continue
        v=compare(x0,k)
        assert (x>e)-(x<e)==v.relation,(p,b,fmt(x),fmt(e),fmt(k))
        if v.answer:assert x==v.answer,(p,b,fmt(x),fmt(v.answer))
        c["compare"]+=1
        c[v.relation]+=1
        if b>1:c["relative"]+=1
        if len(p[0])>2:c["taller"]+=1
        if x<e:
            raw=join(opening(p,diagonal(len(p[0]),1)),b,projection)
            if raw is not None:
                assert raw==k
                c["erase"]+=1
        if a:
            z=join(t,b,projection,total=True)
            if z is not None:
                assert z>=k
                c["z"]+=1
                n=total(start.answer,x0,v,z)
                if n:
                    assert n==a.answer,(p,b,fmt(n),fmt(a.answer))
                    c["rank"]+=1
        if depth and p[-1][1]!=1 and p[-1][0]!=1 and any(p[-1]):
            for j in (1,2):
                q=expand(p,j)
                qd=opening(q,e)
                assert qd.table==expand(t.table,j),(p,b,t,q)
                if (r:=join(qd,b,projection)) is not None:
                    assert r<=k
                    c["terms"]+=1


if __name__=='__main__':
    for h,n in [(2,4),(3,3),(3,4),(4,3)]:
        for p in tables(h,n):check(p,1)
        print(h,n,c,flush=True)
    if '--full' in argv:
        for j,p in enumerate(tables(2,5),1):
            check(p,j%10==1)
            if not j%2000:print(j,c,flush=True)
    for j in range(8000 if '--full' in argv else 1500):
        h=rng.choice([2,2,2,3,4,5])
        a=[]
        for i in range(rng.randrange(3,8)):
            f,g=rng.choices(range(i+1),k=2)
            ok=[0]+[k+1 for k,q in enumerate(a) if k and q[1]!=1]
            a.append((f,g)+tuple(rng.choice(ok) if g!=1 else 0 for _ in range(h-2)))
        check(tuple(a),j%10==1)
    print('OK',c)
