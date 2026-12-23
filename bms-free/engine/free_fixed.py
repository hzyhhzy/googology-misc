"""An outer high cut whose approximants close under epsilon iteration.

Arbitrary height. The rank is the next fixed point of a -> F_a(1).
See free-fixed.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from free_bms import Row,Column,parse,fmt,validate,control,marked
from free_scan import bad,action,closure,Obstruction
from free_local import commands
from free_words import Word
from parents import standard
from arithmetic import head


@lru_cache(256)
def next_fixed(x: Row) -> Row:
    """Least y > x with F_y(1) = y, for a positive principal x."""
    from marked_fast import solve
    assert len(x[0])>=2 and standard(x) and x==head(x)
    zero=(0,)*(len(x[0])-2)
    p=x+((1,1)+zero,(len(x)+1,1)+zero)
    assert marked(p)
    return solve(p).answer


def step(t: int,z: Column,letters: frozenset):
    """A length-independent upper bound on support at the next cut."""
    w=Word('support',(),letters)
    if not bad(t,w):
        ops=[a for c in letters if (a:=action(t,c)) is not None]
        return frozenset(closure((z,),ops)).union(c for c in letters if t not in c)
    lab=commands(t,z,w)
    if isinstance(lab,Obstruction):
        return
    return frozenset((z,)).union(c for c in letters if lab[c][0]=='O').union(
        a for u,a in lab.values() if u=='H')


def bound(p: Row,t: int):
    """All smaller weights L_p^z are supported. Stop with root operations only."""
    h=len(p[0])
    w=frozenset(((p[-1][0],)+(0,)*(h-1),))
    for j in range(len(p)-1,t-1,-1):
        w=step(j,p[j-1],w)
        if not w:
            return
    if all(max(c)<=1 and sum(c[1:])<=1 for c in w):
        return w


def witness(p: Row):
    if not p or len(p[0])<2:
        return
    f,*g=p[-1]
    if f<=1 or sum(g)!=1:
        return
    d=max((i for i,c in enumerate(p[:-1],1) if c[0]==1),default=1)
    for i in range(f,len(p)):
        b,*r=p[i-1]
        if 0<b<f and b in r and b<=d:
            return i,b


def cuts(p: Row):
    if z:=witness(p):
        i,b=z
        for t in range(2,max(2,b)+1):
            if all(not any(1<a<t for a in c) for c in p[t-1:-1]) and bound(p,t):
                yield t


def routes(p: Row,read,red):
    for t in cuts(p):
        if t==2:
            yield next_fixed(p[:1]),t
            return
        a=p[:t-1]
        if not (n:=read(a)):
            continue
        if n<next_fixed(p[:1]):
            yield next_fixed(p[:1]),t
            return
        if (x:=red(a,n)) and n<(y:=next_fixed(x)):
            yield y,t
            return


if __name__=='__main__':
    from sys import argv
    from free_solver import normalize,simple_red
    p=parse(' '.join(argv[1:]))
    validate(p)
    def read(q):
        if r:=normalize(q):
            return r.answer
    v=next(routes(p,read,simple_red),None)
    print(fmt(v[0]) if v else 'OUTSIDE')
