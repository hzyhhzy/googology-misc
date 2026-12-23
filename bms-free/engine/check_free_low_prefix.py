"""Cross-check arbitrary low addresses with a single local high target."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace
import free_solver
from free_bms import expand,turn
from free_box import bypass
from free_band import state
from free_low_prefix import *

c=Counter()


def tables(k,b):
    for p in product(*(product(range(i),[0,1,b] if i>b else range(min(2,i))) for i in range(1,k+1))):
        if any(g==b for f,g in p):yield p


def check(p,b,deep):
    try:
        c['tables']+=1
        mode,j=region(p,b)
        c[mode]+=1
        v=solve(p,b)
        r=last(p)
        assert v and v.x==red(p,b) and v.n>=v.x and standard(v.n)
        if r<b:c['detached']+=1
        elif r<len(p):c['passive']+=1
        if not deep:return
        u=solve(p[:-1],b)
        assert u.n<v.n and (u.x<v.x)==(r==len(p)) and u.x<=v.x
        assert log_head(solve(p[:r],b).n)==v.gamma
        todo=[(p,'prior')]
        q=bypass(p)
        if q!=p and len(q)<14:todo.append((q,'bypass'))
        if any(p[-1]):
            t=turn(p)
            h={g for f,g in t if g>1}
            if len(t)<=14 and len(h)==1:
                s=solve(t,next(iter(h)))
                assert s and s.n==v.n,(p,t,s,v)
                c['turn self']+=1
            elif len(t)<=11:todo.append((t,'turn'))
            for a in (1,2):
                t=expand(p,a)
                if len(t)<=12 and (s:=free_solver.normalize(t,budget=0)):
                    assert s.answer<v.n,(fmt(t),s,v)
                    c['terms']+=1
        for q,k in todo:
            if a:=free_solver.normalize(q,budget=0):
                assert a.answer==v.n,(fmt(p),fmt(q),a,v)
                c[k]+=1
                if k=='prior' and (x:=free_solver.simple_red(q,a.answer)):
                    assert x==v.x,(fmt(p),v,x,a)
                    c['red']+=1
    except Exception:
        print('FAIL',fmt(p),b,flush=True)
        raise


def run(k,randoms):
    free_solver.free_low_prefix=SimpleNamespace(auto=lambda *args:None)
    for n in range(3,k+1):
        for b in range(3,n):
            for i,p in enumerate(tables(n,b)):
                check(p,b,n<=4 or n==5 and i%3==0 or i%173==0)
            print(n,b,c,flush=True)
    rng=Random(8192)
    for i in range(randoms):
        n=rng.randrange(5,13)
        b=rng.randrange(3,n-1)
        p=ONE
        for j in range(2,n+1):
            if j==b+1 and i%2:p+=((b,b),)
            elif j==b+2 and i%2:p+=((b+1,1),)
            else:p+=((rng.randrange(j),rng.choice([0,1,b] if j>b else [0,1])),)
        check(p,b,i%9==0)
        if i%1000==999:print(i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*(map(int,argv[1:]) if len(argv)>1 else (5,2500)))
