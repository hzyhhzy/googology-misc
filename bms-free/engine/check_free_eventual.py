"""Replay finite certificates, incl. the sharp family for every height."""
from collections import Counter
from random import Random
from types import SimpleNamespace
import free_solver
from free_bms import tables
from free_eventual import *
from free_frontier import origins

rng=Random(982356)
d=Counter()


def tight(h):
    assert h>=3
    return ((0,)*h,(0,)*(h-2)+(1,0))+tuple(
        tuple(i if j<i-1 else 2 if j==i else 0 for j in range(1,h+1))
        for i in range(2,h))+((h,)*(h-2)+(0,2),)


def check(p,deep=False):
    if not any(p[-1]):return
    z=seam(p)
    s=z.delay
    k=s+rng.randrange(1,6)
    c=prove(p,k)
    d['all']+=1
    d[c.case]+=1
    d['lag',s]+=1
    q=expand(p,k)
    b=len(expand(p,s))
    a=earliest(expand(p,s+1),b)
    assert earliest(q,b)==a,(fmt(p),c,z)
    if z.constant:
        assert a>=c.cut
    else:
        assert earliest(expand(p,k+1),len(q))==c.cut
    assert s<=max(0,control(p[-1])-2)
    t=expand(p,c.term)
    # Track the labels of the low zeros from their original physical column.
    def labels(p,k):
        m=control(p[-1]);u=p[-1][m-1];n=len(p)
        return list(range(n))+([n if m>1 else u]+list(range(u+1,n)))*k
    old=labels(p,k)
    new=labels(p,c.term)
    if c.widths:
        t=t[:c.widths[0]]
        new=new[:len(t)+1]
        for width in c.widths[1:]:
            new=[new[j] for j in labels(t,1)[:width+1]]
            t=expand(t,1,limit=width)
            assert len(t)==width
        d['cuts']+=len(c.widths)-1
    assert t[:len(q)]==q
    assert len(t)==len(q)+c.shift
    assert b+c.shift>=len(q)
    aa,l=c.cut
    for i in range(aa,len(q)+1):
        for j,v in enumerate(q[i-1],1):
            if i==aa and j<l:continue
            assert (v+c.shift if v>=aa else v)==t[i+c.shift-1][j-1],(fmt(p),c,i,j)
            if j==1 and not v:assert old[i]==new[i+c.shift],(fmt(p),c,i)
    if not deep or not z.constant:return
    def read(a):
        if len(a)<=9 and (v:=free_solver.normalize(a,budget=0)):return v.answer
    if (n:=read(p)) and (v:=solve(p,read)):
        assert n==v[0],(fmt(p),n,v)
        d['rank']+=1
        if s:d['delayed-rank']+=1
        if (x:=read(expand(p,s+2))):
            y=read(expand(p,s+1));a=read(expand(p,s))
            assert diff(y,x)==diff(a,y),fmt(p)
            d['constant-diff']+=1


def run(full):
    free_solver.free_frontier=SimpleNamespace(join=lambda *a:None)
    free_solver.free_eventual=SimpleNamespace(solve=lambda *a:None)
    for h,n in [(1,5),(2,5),(3,4),(4,4 if full else 3)]:
        for i,p in enumerate(tables(h,n)):
            check(p,h<4 or i%31==0)
        print(h,n,d,flush=True)
    for i in range(90000 if full else 2000):
        h=rng.randrange(3,10);n=rng.randrange(2,10)
        p=tuple(tuple(rng.randrange(j+1) if rng.randrange(4)>1 else 0
                      for r in range(h)) for j in range(n))
        check(p)
    for h in range(3,17):
        p=tight(h)
        assert seam(p).delay==h-2
        for j in (h-2,h-1,h):
            crop=len(expand(p,j-1))
            assert (2 in origins(expand(p,j),crop))==(j==h-2)
        check(p)
        d['sharp']+=1
    # After one reaches the left of a seam, one can use its old lower edge.
    assert seam(parse('000 010 000 231')).orbit==(1,2)
    print('OK',d)


if __name__=='__main__':
    import sys
    run('--full' in sys.argv)
