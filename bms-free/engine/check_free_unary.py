"""Exhaustive unary checks, including changes of row at seams."""
from __future__ import annotations
from random import Random
from pathlib import Path
import sys
from itertools import product
from parents import standard
from free_bms import *
from free_unary import normalize as nf
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"bms-one-row"))
from normalize import ordinal_value, standard_pointers


def options(h,i):
    return [(0,)*h] + [(0,)*j+(a,)+(0,)*(h-1-j)
                       for j in range(h) for a in range(1,i)]


def unary_tables(h,n):
    return product(*(options(h,i) for i in range(1,n+1)))


def one(p):
    return tuple(standard_pointers(ordinal_value([max(c) for c in p])))


def check(p,deep=False):
    q = nf(p)
    assert standard(q), (p,q)
    assert all(not any(c[1:]) for c in q)
    plain = len({r for c in p for r,a in enumerate(c) if a})<=1
    if plain:
        assert tuple(c[0] for c in q)==one(p), (p,q,one(p))
    if not control(p[-1]):
        assert q==nf(p[:-1])+(p[-1],)
    else:
        assert nf(turn(p))==q,(p,nf(turn(p)),q)
        if deep:
            assert nf(p[:-1]) < nf(expand(p,1)) < nf(expand(p,2)) < q, p
    return plain


def main():
    rng=Random(63931)
    ct=ind=0
    for h,n in [(1,7),(2,5),(3,5),(4,4),(7,4)]:
        for p in unary_tables(h,n):
            ind+=check(p,h!=1)
            ct+=1
        print(h,n,ct,ind,flush=True)
    for _ in range(450):
        h,n=rng.randint(1,8),rng.randint(5,12)
        p=tuple(rng.choice(options(h,i)) for i in range(1,n+1))
        ind+=check(p,True)
        ct+=1
    print("OK",ct,"including",ind,"independent one-row comparisons.")


if __name__ == '__main__':
    main()
