"""Finite and omega many repetitions of an exterior high cut at one tail head."""
from __future__ import annotations
from typing import NamedTuple
from functools import lru_cache
from arithmetic import times
from free_bms import Row,fmt,parse,marked,expand,validate,control
from free_open import E
from free_fan import KAPPA,o
from free_port import ONE,Answer,phi,value,key
from parents import standard


class Band(NamedTuple):
    power: int       # a positive finite i stands for kappa**i
    active: bool     # lower bound as well as an upper bound
    exact: bool      # the last operation yielded the exact next level


class Base(NamedTuple):
    high: int
    # Silently raising the head's low 0 to 1 preserves this upper bound.
    live_when_set: bool
    state: Band


def small(q: Row):
    # The body points only to its own head or to its own internal columns.
    if all(not g for f,g in q):
        return True
    return marked(q) and value(q)<=E


def seed(p: Row,b: int):
    if not 1<b<=len(p) or max(p[b-1])>1:
        return
    s,g=p[b-1]
    i=b
    while i<len(p) and p[i][0]>=b and p[i][1]!=1 and (
        not p[i][1] or p[i][1]>=b
    ):
        i+=1
    # One positive, self-contained body followed by exterior letters only.
    q=ONE+tuple((a-b+1,t-b+1 if t else 0) for a,t in p[b:i])
    if not g:
        if not small(q):
            return
        if p[i:i+1]==((b,1),):
            # At s=1 this captures epsilon successor after an initial low program.
            return Base(g,True,Band(1,bool(s),False)),i+1
        z=Band(1,False,False)
    elif i==b:
        z=Band(1,bool(s),bool(s))
    elif not s and key(q)==KAPPA:
        z=Band(1,False,False)
    else:
        return
    return Base(g,z.active,z),i


def play(a: Base,b: int,word: Row):
    g,h,(i,r,e)=a
    for f,t in word:
        if (f,t)==(b,1):
            # S followed by a high-1 cut back to the start of S.
            if not h:
                return
            i+=1
            e=r
        elif (f,t)==(1,b):
            # Reset and repeat S with its head set. The unit head has g=0.
            if g or not h:
                return
            r=True
            e=False
        elif max(f,t)<=1:
            if (f,t)==(1,1) and i==1:
                r=h=True
            e=False
        else:
            return
    return Base(g,h,Band(i,r,e))


def through(p: Row,b: int):
    if v:=seed(p,b):
        a,i=v
        return play(a,b,p[i:])


def period(p: Row,b: int):
    m=control(p[-1])
    if not m:
        return
    u=p[-1][m-1]
    if u<=b or (m>1 and p[-1][0]>=u):
        return
    v=expand(p,1)[len(p)-1:]
    if (b,1) in v:
        return v


@lru_cache(8192)
def increment(p: Row,b=2):
    if not 1<b<len(p) or len(p[0])!=2 or max(p[b-1])>1:
        return
    if not (p[-1]==(b,1) or ((p[-1][1] or p[-1][0])>b
                            and any(g==1 for f,g in p[b-1:-1]))):
        return
    if p[-1]==(b,1):
        a=through(p,b)
        if a and a.state.exact:
            return o.omega(KAPPA*a.state.power)
    elif (w:=period(p,b)) and (a:=through(p[:-1],b)):
        z=play(a,b,w)
        if z and z.state.active:
            return o.omega(o.mul(KAPPA,o.ONE))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not n or not (m:=increment(p,b)):
        return
    if not x and n<E:
        x=ONE
    if not x:
        return
    y=o.encode(phi(m,o.read_standard(x)))
    a=Answer(times(n,y),y)
    assert x<y and standard(a.n)
    return a


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if z:=solve(p):
        print(fmt(z.n),fmt(z.x))
    else:
        print('OUTSIDE')
