"""Compare the two actual streams by strict prefix, including arbitrary row gaps."""
from collections import Counter
from random import Random
from free_bms import *
from free_rotate import options


def check(p,d):
    d['inputs']+=1
    for q,b,s in options(p):
        validate(q)
        d['rotations']+=1
        d['lower']+=s<control(p[-1])
        d['cross']+=s>1
        for k in range(4):
            a,r,z=expand(p,k),expand(q,k),expand(p,k+1)
            assert a==r[:len(a)] and r==z[:len(r)] and len(a)<len(r)<len(z),(p,q,k,a,r,z)
            d['sandwich']+=1


if __name__=='__main__':
    d=Counter()
    for h,n in [(1,7),(2,5),(3,4),(4,3)]:
        for p in tables(h,n):
            check(p,d)
    rng=Random(1337331)
    for _ in range(25000):
        n=rng.randrange(3,14)
        h=rng.randrange(1,10)
        p=tuple(tuple(rng.randrange(i+1) if rng.randrange(4)==0 else 0
                      for _ in range(h)) for i in range(n))
        check(p,d)
    print("OK",d)
