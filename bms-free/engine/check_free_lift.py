"""Exhaustive short cases, deeper random tables, terms, exact turns and rewrites."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from free_bms import expand, turn, restart, fmt, marked
from free_lift import domain, solve, reach, o, EPS, solve_fan
from free_fan import fan
from free_box import ranges,Box
from free_rotate import options
from marked_fast import solve as marked_nf
from parents import standard


@lru_cache(5000)
def read(p):
    return solve_fan(p) if fan(p) else solve(p)


def check(p,d,all_terms):
    v=read(p)
    assert v and standard(v.n) and standard(v.x) and v.x<=v.n
    a=reach(p)
    k=('quiet' if not a else 'external' if o.level(a.delta)
       else 'countable' if a.delta else 'gray-heavy' if a.fixed!=EPS else 'gray')
    d[k]+=1
    d['inputs']+=1
    if marked(p):
        assert marked_nf(p).answer==v.n,p
        d['marked']+=1
    if not a:
        if p[-1][0]<p[-1][1]:
            assert read(restart(p))==v,p
        else:
            for q,b,s in options(p,lower=True):
                assert read(q)==v,p
                d['rotations']+=1
    for i in ((0,1,2,3) if all_terms else (1,)):
        w=read(expand(p,i))
        assert w.n<v.n and w.x<=v.x and w.gamma<=v.gamma,(fmt(p),i,w,v)
        d['terms']+=1
    t=read(turn(p))
    assert t==v,(fmt(p),v,t)
    d['turns']+=1
    if all_terms:
        for i,j in ranges(p):
            q=Box(p,i,j).result()
            if fan(q) or domain(q):
                w=read(q)
                assert w.n==v.n,(p,q,v,w)
                d['boxes']+=1


if __name__=='__main__':
    d=Counter()
    for n in range(3,7):
        for p in product(*(tuple(product(range(i),range(min(i,2)))) for i in range(1,n))):
            for f in range(n):
                for u in range(2,n):
                    check(p+((f,u),),d,n<=5)
        print(n,d,flush=True)
    rng=Random(190424)
    for _ in range(2200):
        n=rng.randrange(5,13)
        u=rng.randrange(2,n)
        f=rng.randrange(u,n)
        p=((0,0),)+tuple((rng.randrange(i),rng.randrange(2)) for i in range(2,n))+((f,u),)
        check(p,d,True)
    print("OK",d)
