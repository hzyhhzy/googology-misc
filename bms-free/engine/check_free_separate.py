"""Colour returns, including leading zeros which become a private controller."""
from collections import Counter
from random import Random
from types import SimpleNamespace
import free_solver
from free_solver import normalize
from free_separate import *
from check_free_stable import tables2
from free_bms import turn,expand
from free_pair import red,fill


c=Counter()


def check(p,deep=True):
    n=solve(p)
    if not n:return
    c['low' if all(g!=1 for f,g in p) else 'high']+=1
    assert standard(n) and red(p)<=n<=red(fill(p,2)),(p,n)
    if deep:
        if old:=normalize(p,budget=0):
            c['old']+=1
            assert n==old.answer,(p,n,old)
        if any(p[-1]):
            if y:=solve(turn(p)):
                assert n==y
                c['turn']+=1
            for j in range(3):
                q=expand(p,j)
                z=solve(q)
                if not z and len(q)<=8 and (v:=normalize(q,budget=0)):
                    z=v.answer
                if z:
                    assert z<n,(p,n,q,z)
                    c['terms']+=1
    c['checked']+=1


def run():
    for k in range(2,7):
        for i,p in enumerate(tables2(k)):
            check(p,k<=5 or i%13==0)
        print(k,c,flush=True)
    r=Random(286)
    for i in range(7000):
        p=ONE
        low=r.randrange(2)
        for j in range(1,r.randrange(4,16)):
            f=r.randrange(j+1)
            g=r.randrange(min(j,2)+1)
            if f==1 and not low:f=0
            if g==1 and low:g=0
            p+=((f,g),)
        check(p,i%13==0)
    print('OK',c)


if __name__=='__main__':
    free_solver.free_separate=SimpleNamespace(solve=lambda *a:None,low=lambda *a:None)
    run()
