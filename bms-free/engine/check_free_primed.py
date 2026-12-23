"""Two specializations, old projection tests and genuine terms of nested fans."""
from collections import Counter
from itertools import product
from random import Random

import free_colour as C
import free_loose as G
import free_primed as F
import free_positive,free_solver
from types import SimpleNamespace
from free_bms import expand,fmt,parse
from arithmetic import next_epsilon
from free_solver import simple_red
from check_free_split import answer

D=next_epsilon(C.E)


def check(p,stats,full=False):
    stats['tried']+=1
    z=F.projection(p)
    if z is None:
        return
    stats['in']+=1
    if not full:
        return
    q=G.fill(p,2)
    x=F.red(p)
    y=F.red(q)
    assert x and x<=y and F.solve(q)==y,(fmt(p),x,y)
    more=F.projection(p,2,D)
    assert F.lift(F.o.read_standard(z))==F.lift(F.o.read_standard(more),F.o.read_standard(D))
    stats['base']+=1
    old=C.red(p) or G.red(p)
    if old:
        assert x==old,(fmt(p),x,old)
        stats['projected']+=1
    else:
        stats['extra']+=1
    if len(p)<=8 and (n:=answer(p)):
        assert x<=n<=y,(fmt(p),x,n,y)
        if a:=F.solve(p):
            assert a==n
            stats['rank']+=1
        if a:=simple_red(p,n):
            assert a==x,(fmt(p),a,x)
            stats['red']+=1
    last=()
    for k in range(3):
        u=expand(p,k)
        v=F.red(u)
        if v:
            assert last<=v<=x,(fmt(p),k,last,v,x)
            last=v
            stats['term']+=1


def run():
    d=Counter()
    for n in range(3,7):
        for f in range(2):
            for rest in product(*(tuple(product(range(i),range(3))) for i in range(3,n+1))):
                p=((0,0),(f,0))+rest
                check(p,d,n<6 or d['tried']%16==0)
        print(n,d,flush=True)
    r=Random(9127)
    for _ in range(2500):
        s=r.choice(('00 00 11 21','00 10 20 31','00 00 20 11 31',
                    '00 00 20 11 31 00 50 61 66','00 10 21 00 40 51 44',
                    '00 10 02 10 21 52','00 10 20 31 22 21 22'))
        p=parse(s)
        for i in range(len(p)+1,r.randint(len(p)+1,len(p)+5)):
            p+=((r.randrange(i),r.choice((0,1,2))),)
        check(p,d,True)
    print('OK',d)


if __name__=='__main__':
    # Exclude the rule under test when comparing with the older solvers.
    def skip(*a,**kw):
        return None
    free_positive.free_primed=free_solver.free_primed=SimpleNamespace(
        red=skip,solve=skip,equal=skip)
    run()
