"""Check upper and lower ranks and the least-extension universal property."""
from collections import Counter
from functools import lru_cache
from free_bms import tables,marked
from free_bounds import *
from free_solver import normalize,marked_nf


@lru_cache(10000)
def answer(p):
    t=normalize(p,budget=0)
    return t.answer if t else None


def check(p,all_marked,d):
    d['inputs']+=1
    q=closure(p)
    assert closure(q)==q and ((p==q)==marked(p))
    for t in all_marked:
        if contained(p,t):
            assert contained(q,t),(p,q,t)
            d['minimal']+=1
    n=answer(p)
    u=marked_nf(q)
    if n:
        assert n<=u,(p,q,n,u)
        d['upper']+=1
    for a,i,r in lower(p):
        m=answer(a)
        if m:
            assert m<=(n or u),(p,a,n,m,u)
            d['lower']+=1


if __name__=='__main__':
    d=Counter()
    for h,n in ((2,4),(3,3),(4,3),(2,5)):
        all_marked=tuple(p for p in tables(h,n) if marked(p)) if n<5 else ()
        for p in tables(h,n):
            check(p,all_marked,d)
        print(h,n,d,flush=True)
    print('OK',d)
