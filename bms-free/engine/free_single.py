"""A layer with one outgoing low edge and arbitrary returns to the outer head.

See free-single.zh-CN.md.  The projection is exact for one local fan, and
for nested layers outside the interval [Omega_1, E_1(Omega_2)).
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import times,times_power
from free_bms import Row,parse,fmt,validate
from free_fan import o,KAPPA
from free_forest import Tree,Sweep,LAMBDA,FIRST
from free_open_nested import tree
from free_open import E
from parents import standard


class Value(NamedTuple):
    raw: tuple           # local head when outer high edges are erased
    local: tuple         # local head with the formal outer opening
    upper: tuple         # auxiliary upper bound below FIRST
    exact: tuple|None    # count in the outer index, including a possible correction


def step(x,r,a,level,strict):
    if o.level(a)<level:
        assert r==a
        return o.mul(x,r)
    base=o.maximum(x,o.eps(r)) if strict else x
    return o.collapse(base,a,level,r,verify=True)


def layer(p: Row,t: Tree):
    b=t.first
    kids={u.first:u for u in t.children}
    old,old_high,actual,opened,major=(Sweep(b) for _ in range(5))
    raw=o.ONE
    w=cap=exact=KAPPA if p[b-1][1] else o.ONE
    i=b+1
    while i<=t.end:
        f,g=p[i-1]
        u=kids.get(i)
        internal=g==b
        if u:
            z=layer(p,u)
            a0=a1=z.raw
            a2=a3=z.local
            a4=z.upper
        else:
            a0=o.ONE
            a1=KAPPA if internal else o.ONE
            a2=KAPPA if g==1 else o.ONE
            a3=LAMBDA if internal else a2
            a4=KAPPA if g else o.ONE
        r0=old.enter(i,f,a0,not u)
        d0=old_high.enter(i,f,a1,not u)
        r=actual.enter(i,f,a2,not u)
        d=opened.enter(i,f,a3,not u)
        top=major.enter(i,f,a4,not u)
        raw=step(raw,r0,d0,1,internal)
        w=step(w,r,d,2,internal)
        cap=o.mul(cap,top)
        if not o.level(w):
            assert w==raw
            exact=w
        elif o.cmp(w,FIRST)>=0:
            exact=w
        elif o.level(d)==2:
            # The first local high pulse reaching the formal base exactly.
            assert w==KAPPA
            if not kids:
                assert g==1 and o.cmp(top,KAPPA)>0
            exact=top
        else:
            exact=o.mul(exact,r)
        i=u.end+1 if u else i+1
    if o.level(w) and o.cmp(w,FIRST)<0:
        if kids:
            exact=None
        assert o.cmp(w,cap)<=0 and o.cmp(cap,FIRST)<0
    else:
        cap=w
    if exact:
        assert o.cmp(w,exact)<=0 and o.cmp(exact,cap)<=0
    return Value(raw,w,cap,exact)


@lru_cache(8192)
def projection(p: Row,b=2):
    if not p or len(p[0])!=2 or not 1<b<=len(p) or p[b-1][0]!=1:
        return
    if any(f==1 for f,g in p[b:]):
        return
    if t:=tree(p,b,coloured=True,plain=True):
        return layer(p,t)


def result(v,x):
    a=v.exact
    if a is None:
        return
    if not o.level(a):
        return o.mul(x,a)
    return o.collapse(o.maximum(x,o.eps(v.raw)),a,1,v.raw,verify=True)


def red(p,b=2,x=None):
    if b==2:
        x=p[:1]
    if x and (v:=projection(p,b)) and (y:=result(v,o.read_standard(x))):
        out=o.encode(y)
        assert standard(out)
        return out


def solve(p,b=2,n=None,x=None):
    if b==2:
        n=x=p[:1]
    if not n or not all(f for f,g in p[b:]):
        return
    v=projection(p,b)
    if not v or v.exact is None:
        return
    if not o.level(v.exact):
        return times_power(n,o.encode(v.exact))
    if not x and n<E:
        x=p[:1]
    if x:
        return times(n,red(p,b,x))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=projection(p):
        for key,value in v._asdict().items():
            print(key,o.show(value) if value is not None else '?')
        y=red(p)
        print('X',fmt(y) if y else '?')
        t=solve(p)
        print('N',fmt(t) if t else '?')
    else:
        print('OUTSIDE')
