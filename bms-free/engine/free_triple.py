"""Power of (0,1,1) after a positive rooted prefix in height three.

See free-triple.zh-CN.md. The index jump after the first copy is an
epsilon successor. A private H-root can also be attached to any prefix.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from arithmetic import times,translate,next_epsilon
from free_bms import Row,control,expand,turn,marked,validate,parse,fmt
from free_epsilon import iterate
from parents import standard


O=(0,0,0)
G=(1,1,0)
H=(0,1,0)
K=(1,1,1)
J=(0,1,1)
ONE=(O,)
OMEGA=(O,(1,0,0))


def join(a: Row,u: Row,b=1):
    """Append a sequence using its relative 1 for b and new addresses from 2."""
    return a+tuple(tuple(b if v==1 else v+len(a)-1 if v else 0 for v in c) for c in u)


def turn_at(p: Row,i: int):
    """Turn one top control in a prefix with no later use of the inside."""
    if len(p[0])!=3 or not (1<i<=len(p) and (s:=p[i-1][-1])):
        return
    if any(s<v<=i for c in p[i:] for v in c):
        return
    w=i-s
    return turn(p[:i])+tuple(tuple(v+w if v>i else v for v in c) for c in p[i:])


def protect(p: Row,b: int):
    for i in range(len(p),b,-1):
        if p[i-1][2]==b:
            p=turn_at(p,i)
            if not p:
                return
    return p


def box2(p: Row,a: int,b: int):
    """Interval move on the middle row. Returns None if a guard fails."""
    if not 1<=a<=b<len(p):
        return
    targets={t for f,g,t in p if t}
    sites=set()
    for i,(f,g,t) in enumerate(p[b:],b+1):
        if a<=f<=b or a<=t<=b or a<g<=b:
            return
        if g==a:
            if t or i in targets:
                return
            sites.add(i)
    if not sites:
        return
    out=list(p[:b])+[O]
    addr=list(range(b+1))
    for i,c in enumerate(p[b:],b+1):
        start=len(out)+1
        addr.append(start)
        z=tuple(addr[v] for v in c)
        if i in sites:
            out.append((z[0],)+p[a-1][1:])
            out.extend(tuple(v+start-a if v>=a else v for v in u) for u in p[a:b])
            out.append((b+1,0,0))
        else:
            out.append(z)
    return tuple(out)


def vblock(u: Row,k: int):
    return (H,)+translate(u+(J,)*k,1)


def tblock(u: Row,k: int):
    p=ONE+u
    for i in range(1,k+1):
        p=join(p,vblock(u,i))
    return p[1:]


def serial(base: Row,t: Row,count: int):
    """The rank-preserving boxes start from this chain of H-headed copies."""
    p=base
    a=1
    for i in range(count):
        b=len(p)+1
        p=join(p+((0,a,0),),t,b)
        a=b
    return p


def separate(base: Row,t: Row,count: int):
    """Closed formula for the result of the boxes, including the private links."""
    keys=[]
    p=base
    for i in range(count):
        keys.append(len(p)+1)
        b=len(p)+2
        p+=ONE+translate(base,b-1)
        for v in keys:
            p=join(p+((v,0,0),),t,b)
    return p


@lru_cache(4096)
def normal(p: Row):
    from marked_fast import solve
    assert marked(p)
    return solve(p).answer


@lru_cache(4096)
def seed(w: Row):
    if not w or not all(f for f,g,t in w):
        return
    z=protect(ONE+w,1)
    if z and marked(z) and G in z and all(t!=1 for f,g,t in z):
        return z[1:]


class Plan(NamedTuple):
    b: int
    u: Row
    k: int | None       # None stands for a cofinal omega sequence.


def plans(p: Row):
    if not p or len(p[0])!=3 or len(p)<3:
        return
    s,g,b=p[-1]
    choices=[]
    if not s and g and b==g:
        choices.append((p,g,False))
    # A last unit turn with the same exterior J as its entire period.
    if (m:=control(p[-1])) and p[-1][m-1]==len(p)-1 and all(
        z<len(p)-1 for z in p[-1][:m-1]
    ):
        f,g,t=expand(p,1)[-1]
        if g and not f and g==t:
            choices.append((p[:-1],g,True))
    for q,b,loop in choices:
        if not 1<=b<len(q) or (b>1 and q[b-1]!=H):
            continue
        i=len(q)
        while i>b and q[i-1]==(0,b,b):
            i-=1
        if any(0<v<b for c in q[b:i] for v in c):
            continue
        if u:=seed(translate(q[b:i],1-b)):
            yield Plan(b,u,None if loop else len(q)-i)


def solve(z: Plan,n: Row=ONE,x: Row=ONE):
    b,u,k=z
    r=normal(join(x,u)+((len(x)+1,0,0),))
    assert x<r
    if k is None:
        y=iterate(r,OMEGA)
    else:
        assert k>=1
        y=r+(G,)*(k-1)
        assert standard(y)
    return times(n,y),normal(ONE+u) if b==1 else x


def routes(p: Row,read,red):
    for z in plans(p):
        if z.b==1:
            yield solve(z),z
        elif (n:=read(p[:z.b-1])) and (x:=red(p[:z.b-1],n)):
            yield solve(z,n,x),z


if __name__=='__main__':
    from free_solver import normalize,simple_red
    from sys import argv
    p=parse(" ".join(argv[1:]))
    validate(p)
    def read(q):
        v=normalize(q)
        return v.answer if v else None
    v=next(routes(p,read,simple_red),None)
    print(fmt(v[0][0]),fmt(v[0][1])) if v else print('OUTSIDE')
