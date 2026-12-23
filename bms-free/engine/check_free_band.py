"""Cross-check all eligible splits, long mixed backgrounds and passive suffixes."""
from random import Random
from collections import Counter
from sys import argv
from free_bms import *
from free_band import extend,state,flat,last,log_head,red,packet,detached
import free_dual
import free_solver
from free_single_length import solve as single
from free_flexible import tree


def randoms(n,seed=615048):
    r=Random(seed)
    bases=['00 01','00 10','00 11','00 00 22 32 42 31','00 10 01 32',
           '00 00 22','00 11 02 32','00 11 02 32 40','00 10 01 10 21',
           '00 01 22 32 42 51 00 72 10 80','00 00 22 10 40 21']
    for k in range(n):
        p=parse(r.choice(bases))
        for j in range(1+(k%7==0)):
            b=len(p)+1
            f=0 if k%3==0 else 1
            p+=((f,r.randrange(2)),)
            for i in range(b+1,b+1+r.randrange(1,8)):
                f=r.choice([0,0,*([1,1] if k%3==2 else []),*range(b,i)])
                p+=((f,r.choice([0,1,1,b,b])),)
            if k%4==1:
                p+=((b,1),(0,b),(len(p)+2,1))
        yield p


def check(p,c,deep):
    a=state(p)
    if not a:return
    assert a.x<=a.n and a.gamma==log_head(state(p[:last(p)]).n)
    c['computed']+=1
    if u:=free_dual.state(p):
        assert a==u,(p,a,u)
        c['dual']+=1
    for b in range(3,len(p)+1):
        if flat(p,b) and (s:=state(p[:b-1])):
            z=extend(p,b,s)
            assert a==z,(p,b,a,z,s)
            assert a.x==red(p,b,s.x)
            c['cuts']+=1
            r=last(p)
            c['detached' if r<b else 'passive' if r<len(p) else 'active']+=1
            if v:=single(p,b,s.n,s.x):
                assert a==v,(p,b,a,v,s)
                c['single']+=1
    if deep or (len(p)<=5 and not free_dual.state(p)):
        if old:=free_solver.normalize(p,budget=0):
            assert a.n==old.answer,(p,a,old)
            c['other']+=1
        if v:=tree(p):
            assert a==v,(p,a,v)
            c['tree']+=1
        if any(p[-1]):
            prev=()
            for i in range(3):
                q=expand(p,i)
                if u:=state(q):
                    assert prev<u.n<a.n and u.x<=a.x,(p,q,a,u)
                    prev=u.n
                    c['terms']+=1
                elif len(q)<10 and (z:=free_solver.normalize(q,budget=0)):
                    assert prev<z.answer<a.n,(p,q,a,z)
                    prev=z.answer
                    c['other terms']+=1
            if v:=state(turn(p)):
                assert a.n==v.n and (p[-1]==(1,0) or a==v)
                c['turn']+=1


def run(max_size=5,trials=3000):
    c=Counter()
    for k in range(2,max_size+1):
        for i,p in enumerate(tables(2,k)):
            check(p,c,k<5 or i%71==0)
        print(k,c,flush=True)
    for i,p in enumerate(randoms(trials)):
        try:check(p,c,i%17==0)
        except:
            print(i,p)
            raise
        if i%500==499:print('random',i+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from types import SimpleNamespace
    free_solver.free_band=SimpleNamespace(solve=lambda *a:None,state=lambda *a:None,flat=lambda *a:False)
    run(*(int(s) for s in argv[1:]))
