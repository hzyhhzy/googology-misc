"""Raw opening, true child bounds and comparisons independent of the new formula."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace

from free_bms import expand,fmt,parse
from free_fan import o,KAPPA
from free_forest import Tree
from free_open_nested import tree
from free_single import projection,red,solve,FIRST
from free_activity import last
import free_solver
import free_forest
import free_primed
import free_loose
from free_weighted import cells,scan
from free_open_high import lift
from parents import diagonal,standard

D=diagonal(2,3)
ROOT=((0,0),)


def check(p,c,full=True):
    t=tree(p,coloured=True,plain=True)
    v=projection(p)
    if not v:
        return
    c['in']+=1
    if t.children:
        c['nested']+=1
    else:
        q=tuple((max(0,f-1),int(g==2)) for f,g in p[1:])
        assert v.raw==o.read_standard(scan(cells(q,marks=[]))[1])
        w={i:D for i,(f,g) in enumerate(p[1:],1) if g==1}
        a=scan(cells(q,w,[]))[1]
        assert lift(o.read_standard(a),o.read_standard(D))==v.local,(p,v,a)
        c['two bases']+=1
        if v.local!=v.exact:
            c['raised']+=1
    if o.cmp(v.local,FIRST)>=0:
        c['large']+=1
    assert o.cmp(o.support(v.local,1),o.eps(v.raw))<=0
    assert o.cmp(o.support(v.upper,1),o.eps(v.raw))<=0
    assert o.cmp(o.eps(v.raw)[0].body if o.eps(v.raw) else (),FIRST)<0
    x=red(p)
    if x:
        assert standard(x)
        c['X']+=1
    if not full:
        return
    if x:
        if y:=red(p[:-1]):
            assert y<=x and (y<x)==(last(p)==len(p)),(p,y,x)
        old=free_primed.red(p) or free_loose.red(p) or free_forest.red(p)
        if old:
            assert old==x,(p,old,x)
            c['old X']+=1
        if z:=free_solver.normalize(p,budget=0):
            assert x<=z.answer,(p,x,z)
            if a:=free_solver.simple_red(p,z.answer):
                assert a==x,(p,x,a)
                c['cross X']+=1
            if a:=solve(p):
                assert a==z.answer,(p,a,z)
                c['cross N']+=1
    if len(p)<3 or p[-1][1]==1 or p[-1]==(2,0):
        return
    prev=None
    for k in range(4):
        q=expand(p,k)
        a=projection(q)
        if not a:
            continue
        for key in 'raw','local','upper':
            assert o.cmp(getattr(a,key),getattr(v,key))<=0,(key,p,q,v,a)
            if prev:
                assert o.cmp(getattr(prev,key),getattr(a,key))<=0,(key,p,q,prev,a)
        if x and (u:=red(q)):
            assert u<=x,(p,q,x,u)
        prev=a
        c['terms']+=1


def build(r,p,b,n):
    addresses=[b]
    while len(p)<n:
        i=len(p)+1
        f=r.choice([0,b]+addresses)
        if i<n and r.randrange(3)==0:
            top=r.randrange(i+1,n+1)
            p=build(r,p+((f,r.randrange(2)),),i,top)
        else:
            p+=((f,r.choice([0,1,b,b])),)
            addresses.append(i)
    return p


def run():
    c=Counter()
    for n in range(2,7):
        for g in (0,1):
            for t in product(*(tuple(product([0]+list(range(2,i)),range(3)))
                               for i in range(3,n+1))):
                check(ROOT+((1,g),)+t,c,n<=5 or c['in']%11==0)
        print(n,c,flush=True)
    r=Random(382)
    for i in range(7000):
        p=build(r,ROOT+((1,r.choice((0,0,1))),),2,r.randrange(6,13))
        check(p,c,i%2==0)
    for i in range(800):
        p=parse("00 10 22 31")
        for j in range(5,r.randrange(6,11)):
            p+=((r.choice([0,*range(2,j)]),r.randrange(3)),)
        check(p,c)
    v=projection(parse("00 10 22 31"))
    assert v.local==KAPPA and v.exact==o.omega(o.add(KAPPA,KAPPA))
    assert red(parse("00 10 22 31"))==parse("00 11 21")
    print("OK",c)


if __name__=='__main__':
    def skip(*a,**kw):
        return None
    free_solver.free_single=SimpleNamespace(red=skip,solve=skip)
    run()
