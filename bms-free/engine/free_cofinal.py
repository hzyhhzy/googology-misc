"""Finite replay certificates for arbitrary two-row control increments.

For P with live last column and k>0 produce a later term and a descendant
carrying another copy of the increment from P[0] to P[k].  The certificate
is independent of the choice of low-zero colours.  See free-cofinal.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from free_bms import Row,expand,fmt,parse,validate
from free_activity import scan


class Certificate(NamedTuple):
    kind: str
    term: int
    path: tuple[int,...]  # truncate first, then take first terms up to the given widths
    erased: int           # this low cell does not contribute to the source increment
    cut: int              # first source position translated to the right
    shift: int


def erase(p: Row,t: int):
    return p[:t-1]+((0,p[t-1][1]),)+p[t:] if t else p


def outer(p,u):
    """Addresses reachable by following high cuts below u; store witnesses."""
    witness={}
    for i in range(u,len(p)):
        g=p[i-1][1]
        if 0<g<u:
            witness[g]=(i,)
    for s in range(u-1,0,-1):
        if s in witness:
            for i in range(s,u):
                g=p[i-1][1]
                if 0<g<s:
                    witness[g]=witness[s]+(i,)
    return witness


def shrink(p,a,b):
    """Lower L_a via the first contributing column b>=a, inside one block."""
    if 0<p[b-1][0]<a:
        return (b,)
    g=p[b-1][1]
    assert 0<g<a
    paths={g:(b,)}
    for s in range(g,0,-1):
        if s not in paths:continue
        for i in range(s,a):
            f,t=p[i-1]
            if s<i and 0<f<s:
                return paths[s]+(i,)
            if 0<t<s:
                paths[t]=paths[s]+(i,)
    raise AssertionError((p,a,b))


def prove(p: Row,k: int) -> Certificate:
    """Construct a certificate. All indices, including limits, are one-based."""
    if k<=0 or not p or len(p[0])!=2 or not any(p[-1]):
        raise ValueError("expected a live two-row control and k>0")
    f,g=p[-1]
    u=g or f
    w=len(p)-u
    if not g or f<u:
        return Certificate('separate',2*k,(),0,u+w,k*w)
    high=outer(p,u)
    t=min(high,default=u)
    a0=expand(p,k)
    h=len(a0)
    # The first column of the new block has index h+1.
    def copy(kind,first,plan,drop=0):
        # Each entry (use_low,i) goes to the copy of i in the first term.
        q=expand(p,k+1)[:first]
        route=[first]
        def lower():
            nonlocal q
            while q[-1][1]:
                q=expand(q,1,limit=len(q))
                route.append(len(q))
        for low,i in plan:
            if low:lower()
            s=q[-1][1] or q[-1][0]
            assert (low or q[-1][1]) and 0<s<=i<len(q),(p,q,k,s,i)
            width=len(q)+i-s
            q=expand(q,1,limit=width)
            route.append(width)
        if not drop:lower()
        s=q[-1][1] or q[-1][0]
        assert 0<s<=u and (not drop or s==q[-1][1]==drop)
        shift=len(q)-s
        route.append(h+shift)
        return Certificate(kind,k+1,tuple(route),drop,s,shift)

    for i in range(u+1,len(p)):
        if 0<p[i-1][0]<u:
            return copy('low-exit',i+(k+1)*w,())
    for s,chain in high.items():
        for i in range(s+1,u+1):
            if 0<p[i-1][0]<s:
                return copy('high-exit',chain[0]+(k+1)*w,
                            [(False,j) for j in chain[1:]+(i,)])
    activity=tuple(scan(erase(p[:-1],t),(t,)))
    if activity[-1]<f:
        if t==u:
            return Certificate('shift',2*k,(),t,u,k*w)
        chain=high[t]
        return copy('high-copy',chain[0]+(k+1)*w,
                    [(False,j) for j in chain[1:]],t)

    steps=[]
    a=f
    while a>u:
        b=next(i for i in range(a,len(p)) if activity[i-1]==i)
        route=shrink(p,a,b)
        steps.append((True,route[0]))
        steps.extend((False,i) for i in route[1:])
        a=p[route[-1]-1][0]
        assert a>=u
    plan=[]
    for j in range(k,-1,-1):
        plan.extend((low,i+j*w) for low,i in steps)
        if j:
            plan.append((True,u+j*w))
    return copy('chain',h+1,plan)


if __name__=='__main__':
    from argparse import ArgumentParser
    a=ArgumentParser(description=__doc__)
    a.add_argument('columns',nargs='+')
    a.add_argument('-k',type=int,default=2)
    v=a.parse_args()
    p=parse(' '.join(v.columns))
    validate(p)
    print(prove(p,v.k))
