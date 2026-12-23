"""Compare grouped two-colour fans with the direct algorithms and actual cuts."""
from free_bms import expand,turn,control,tables
from free_flexible import *
import free_solver
from types import SimpleNamespace
from free_solver import normalize,simple_red
from free_fan import fan
from free_activity import last
from free_single_length import solve as sing
from parents import standard
from collections import Counter
from random import Random
c=Counter()
def check(p,comp=True):
    z=tree(p)
    if not z:return
    c['hit']+=1
    assert standard(z.n) and z.x<=omega(z.gamma)<=z.n
    if fan(p):c['flat']+=1
    if len(p)>1:
        u=tree(p[:last(p)])
        if u:
            assert u.n==omega(z.gamma) and u.x==z.x,(fmt(p),u,z)
            c['act']+=1
    if s:=sing(p):assert z==s,(fmt(p),z,s)
    if comp:
        a=normalize(p,budget=0)
        if a:
            assert a.answer==z.n,(fmt(p),fmt(z.n),fmt(a.answer),a.proof)
            c['cross']+=1
            if x:=simple_red(p,a.answer):
                assert x==z.x,(fmt(p),fmt(z.x),fmt(x),a.proof)
                c['red']+=1
    if comp and control(p[-1]):
        q=turn(p)
        if s:=tree(q):
            assert s.n==z.n and (p[-1]==(1,0) or s==z),(fmt(p),z,fmt(q),s)
            c['turn']+=1
        for k in range(3):
            q=expand(p,k)
            if s:=tree(q):
                assert s.n<z.n and s.x<=z.x,(fmt(p),z,k,fmt(q),s)
                c['term']+=1
rng=Random(78473)
def build(n,d=0):
    q=((0,0),)
    addr=[0,1]
    while len(q)<n:
        i=len(q)+1
        f=rng.choice([0,0]+addr)
        g=rng.randrange(2)
        if d<=2 and not g and n>i and rng.randrange(2)==0:
            m=rng.randint(2,n-i+1)
            u=build(m,d+1)
            q+=((f,g),)+tuple(tuple(t+i-1 if t else 0 for t in col) for col in u[1:])
        else:
            q+=((f,g),)
        addr.append(i)
    return q

if __name__=="__main__":
    free_solver.free_flexible=SimpleNamespace(solve=lambda *a,**kw:None, tree=lambda p:None)
    for n in range(2,7):
        for j,p in enumerate(tables(2,n)):
            if not fan(p):check(p,n<6 or j%23==0)
        print(n,c,flush=True)
    for j in range(6000):
        p=build(rng.randint(5,13))
        assert chunks(p) and tree(p),fmt(p)
        check(p,j%5==0)
    print(c)
