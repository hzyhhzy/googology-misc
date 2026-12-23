"""Regression tests for the last double-edge theorem."""
from __future__ import annotations
from collections import Counter
from random import Random
from check_free_unary import options, unary_tables
from free_bms import *
from free_unary import normalize as un
from free_peak import normalize as nf, peak
from parents import standard, diagonal
from marked_fast import solve as marked_normalize


def all_peaks(h,n):
    for prefix in unary_tables(h,n-1):
        for c in product(range(n),repeat=h):
            p=prefix+(c,)
            if peak(p):
                yield p


def samples(rng,count):
    for _ in range(count):
        h=rng.randint(2,6)
        n=rng.randint(3,10)
        prefix=tuple(rng.choice(options(h,i)) for i in range(1,n))
        while True:
            r,s=sorted(rng.sample(range(h),2))
            c=[0]*h
            c[r],c[s]=rng.randint(1,n-1),rng.randint(1,n-1)
            p=prefix+(tuple(c),)
            if peak(p):
                yield p
                break


def check(p,stats,deep=True):
    h = validate(p)
    z=peak(p)
    assert z
    q=nf(p)
    assert standard(q),(p,q)
    assert nf(turn(p))==q, ("turn",p,q,nf(turn(p)))
    ep=q[1][1]!=0
    if ep:
        assert q==((0,)*h,(1,1)+(0,)*(h-2))
    else:
        assert all(not any(c[1:]) for c in q)
    if z.address<z.cut:
        assert not ep
        assert un(restart(p))==q
    if marked(p):
        assert marked_normalize(p).answer==q
        stats['marked']+=1
    if deep:
        a,b,c=map(lambda k:un(expand(p,k)),range(1,4))
        assert a < b < c < q,("descent",p,a,b,c,q)
    stats['all']+=1
    stats['epsilon' if ep else 'small']+=1
    if z.address<z.cut:
        stats['external']+=1


if __name__=='__main__':
    stats=Counter()
    for h,n in [(2,4),(3,4),(2,5)]:
        for p in all_peaks(h,n):
            check(p,stats)
        print(h,n,stats,flush=True)
    for p in samples(Random(85692),600):
        check(p,stats)
    print("OK",stats)
