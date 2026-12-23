"""Compare the extraction of rigid one-root packets with other solvers."""
from collections import Counter
from free_bms import tables
from free_solver import normalize,simple_red
import free_weighted
from free_weighted import *


def read(p):
    if v:=normalize(p,budget=2):
        return v.answer


def check(p,d,compare):
    if not (u:=partition(p)):
        return
    d['partition']+=1
    b=1
    for i,t in u:
        assert i==b and i<=t and t-i+1<len(p)
        assert p[i-1][1]<=1
        if t>i:
            assert not p[i-1][1]
            assert all(f>=i and (not g or g>=i) for f,g in p[i:t])
            assert all(not i<z<=t for c in p[t:] for z in c)
        b=t+1
    assert b==len(p)+1
    if not compare:
        return
    q,w=compress(p,read)
    a,x=solve(p,read)
    d['calculated']+=1
    assert standard(a) and standard(x)
    if n:=read(p):
        assert n==a,(p,u,n,a)
        d['rank']+=1
        if t:=simple_red(p,n):
            assert x==t,(p,x,t)
            d['head']+=1


if __name__=='__main__':
    d=Counter()
    free_weighted.solve=lambda p,read:None
    for j in range(2,7):
        for i,p in enumerate(tables(2,j)):
            check(p,d,j<=5 or i%109==0)
        print(j,d,flush=True)
    print("OK",d)
