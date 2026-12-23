"""Compare proved routes, turns, and consecutive actual expansion terms."""
from collections import Counter
from functools import lru_cache
from argparse import ArgumentParser
from free_bms import *
from free_solver import normalize
from free_fill import choices,lower,redundant
from free_box import ranges,Box
from free_private import options
from free_rotate import private
from free_rows import compress
from free_bridge import bridge,interval
from parents import standard


@lru_cache(10000)
def answer(p,budget):
    r=normalize(p,budget=budget)
    return r.answer if r is not None else None


def alternatives(p):
    yield 'rows',compress(p)
    yield 'bridge',bridge(p)
    for w in choices(p):
        yield 'fill',w.apply(p)
    for i in redundant(p):
        yield 'redundant',lower(p,i)
    for a,b in ranges(p):
        yield 'box',Box(p,a,b).result()
    for q,_ in private(p,lower=False):
        yield 'rotate',q
    for q,_ in options(p):
        yield 'private',q
    if control(p[-1]):
        yield 'turn',turn(p)
        yield 'restart',restart(p)


def check(p,stats,budget,verify,deep):
    stats['inputs']+=1
    n=answer(p,budget)
    if n is None:
        return
    stats['success']+=1
    assert n and len(n[0])==len(p[0]) and standard(n),(p,n)
    if not verify:
        return
    # Monotonicity of expansion ranks with their index.
    last=None
    live=bool(control(p[-1]))
    for j in ((0,1,2) if live else (0,)):
        q=expand(p,j)
        t=answer(q,max(0,budget-1) if j==0 else deep)
        if t is not None:
            assert (last is None or last<t) and t<n,('term',p,n,j,q,t,last)
            if not live:
                assert t+(p[-1],)==n
            stats['terms']+=1
            last=t
    if (a:=interval(p)):
        x=answer(a[0],deep)
        y=answer(a[1],deep)
        assert x is None or x<=n,('bracket-low',p,n,a,x)
        assert y is None or n<=y,('bracket-high',p,n,a,y)
    for rule,q in alternatives(p):
        if p==q:
            continue
        t=answer(q,deep)
        if t is not None:
            assert n==t,(rule,p,n,q,t)
            stats[rule]+=1


if __name__=='__main__':
    cli=ArgumentParser()
    cli.add_argument("height",type=int)
    cli.add_argument("width",type=int)
    cli.add_argument("--budget",type=int,default=3)
    cli.add_argument("--deep",type=int,default=0)
    cli.add_argument("--only",action='store_true')
    cli.add_argument("--all",action='store_true')
    cli.add_argument("--count",type=int,default=0)
    args=cli.parse_args()
    stats=Counter()
    for i,p in enumerate(tables(args.height,args.width)):
        if args.count and i>=args.count:
            break
        check(p,stats,args.budget,not args.only,args.deep)
        if (i+1)%1000==0:
            print(i+1,stats,flush=True)
    if args.all:
        assert stats['success']==stats['inputs']
    print("OK",stats)
