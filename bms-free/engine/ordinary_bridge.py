"""Raise a suffix across an interval, checked by an aligned periodic comparison.

All input and output columns use absolute parent addresses.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, chain, control, depths, expand, natural, validate
from interior import splice
import flex
from periodic import Frame, pattern
from ordinary_repeat import add_before


class Lift(NamedTuple):
    start:int
    end:int
    t:int
    retain:int
    frame:Frame
    result:Row


def candidate(p: Row,c: int,x: int):
    """A cover, ignoring all input after x. Positions are inclusive."""
    if not 1<c<x<=len(p):
        return None
    w=p[c-1]
    z=p[x-1]
    t=sum(y>=c for y in z)
    m=control(z)
    if not 0<t<m or t>control(w) or any(c not in chain(p,x,j) for j in range(t)):
        return None
    y=w[:t]+z[t:]
    if y<=w:
        return None
    q=p[:c-1]+(y,)
    try:
        validate(q)
    except ValueError:
        return None
    if w[t] and w[t] not in chain(q,c,t):
        return None
    return q,t


def comparison(p: Row,q: Row,t: int,*,budget=1000):
    """Match D,U,z into periods of D,y. D matches identically, c to the first seam."""
    xp,yp=pattern(p),pattern(q)
    assert xp.start==yp.start and xp.active==yp.active
    a=xp.start
    c=len(q)
    first=tuple(range(1,a))
    im=list(range(c+1))
    kmax=len(p)-c+1
    dest=expand(q,kmax+1)
    deg=flex.incoming(expand(p,2))
    deg[c]=max(deg[c],t+1)
    if not flex.permitted(dest,c,deg[c],p[c-1]):
        return None
    def more(i):
        nonlocal budget
        if i==len(p):
            d=((im[-1]-a)//yp.step+1)*yp.step
            f=Frame(first,tuple(im[a:]),d)
            if (all(im[p[-1][j]] in chain(dest,a+d,j) for j in range(t))
                    and flex.check(p,q,f)):
                return f
            return None
        required=tuple(im[y] for y in p[i-1])
        for v in range(im[-1]+1,len(dest)-yp.step-(len(p)-i-1)+1):
            budget-=1
            if budget<0:
                return None
            if flex.permitted(dest,v,deg[i],required):
                im.append(v)
                z=more(i+1)
                im.pop()
                if z:
                    return z
        return None
    return more(c+1)


def lift(p: Row,c: int,x: int):
    result=candidate(p,c,x)
    if not result:
        return None
    q,t=result
    # Repeat just the child branch in use when later columns enter it.
    if x<len(p) and p[x][0]>c:
        start=x
        while start>c and p[start-1][0]>c:
            start=p[start-1][0]
        if p[x][0]<start or p[start-1][0]!=c:
            return None
        r=add_before(p,start,x)
    else:
        start=x+1
        r=p
    # The replaced copy ends at x, irrespective of the duplication above.
    if any(any(c<y<=x or y==c and j>t+1 for j,y in enumerate(v,1)) for v in r[x:]):
        return None
    answer=splice(r,c,x,q[-1:],head=True)
    if natural(depths(answer))!=answer:
        return None
    frame=comparison(p[:x],q,t)
    if frame is not None:
        return Lift(c,x,t,start,frame,answer)


def lifts(p: Row):
    for x in range(3,len(p)+1):
        for c in chain(p,x,0):
            if c==1:
                break
            u=lift(p,c,x)
            if u:
                yield u

def slide(p: Row,r: int,a: int,b: int):
    """Candidate from a higher-row obstruction. Not itself a rank test."""
    if not 1<=a<b<=len(p) or not r:
        return None
    if p[a-1][r+1:]<p[b-1][r+1:]:
        if b!=len(p):
            return None
        q=p[:a-1]+(p[a-1][:r]+p[b-1][r:],)
    elif p[a-1][r+1:]==p[b-1][r+1:]:
        if any(a<=j<b for c in p[b:] for j in c):
            return None
        q=p[:a]+tuple(tuple(y-b+a if y>=b else y for y in c) for c in p[b:])
    else:
        return None
    if natural(depths(q))==q:
        return q
    return None


def shorten(p: Row):
    """One strong certificate for each direction. No assumption of standardness."""
    from ordinary_order import first_violation
    from periodic import witness
    v=first_violation(p,check=False)
    if not v or not v.row:
        return None
    q=slide(p,*v)
    if q is None or not control(p[-1]) or not control(q[-1]):
        return None
    if v.later==len(p):
        pos=tuple(range(1,v.earlier))+(v.later,)
    else:
        pos=tuple(range(1,v.earlier))+tuple(range(v.later,len(p)+1))
    if not flex.cover_at(q,p,pos):
        return None
    # Use the fast complete ordinary test before the delayed search.
    if witness(p,q,nodes=2500) or (len(p)<=11 and flex.witness(p,q,nodes=2500)):
        return q
    return None
