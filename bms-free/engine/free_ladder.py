"""Limits of successive double edges, equal low predecessors and high resets."""
from __future__ import annotations
from arithmetic import times
from free_bms import Row,control,expand
from parents import diagonal


def strip(p,active):
    return tuple(tuple(c[r] for r in active) for c in p)


def units(p):
    """Return the current head, total G count and number of completed units."""
    if not p or p[0]!=(0,0):
        return
    u=1
    stars=0
    changes=0
    for j,(a,b) in enumerate(p[1:],2):
        if not b and a in (0,u):
            continue
        if a==b==u:
            stars+=1
        elif not a and (b==u or b==j-1 and p[j-2][1]==u):
            u=j
            changes+=1
        else:
            return
    return u,stars,changes


def value(p,*,after_omega=False):
    """Finite units ending in a double edge, or the height-independent limit."""
    h=len(p[0])
    if after_omega:
        return ((0,)*h,(1,1)+(0,)*(h-2),(2,)+(0,)*(h-1))
    if h!=2 or not p[-1][0] or p[-1][0]!=p[-1][1]:
        return
    if (z:=units(p)) and z[1]>0:
        return ((0,0),)+((1,1),)*z[1]


def limit(p):
    if not p or not (m:=control(p[-1])):
        return
    a=expand(p,2)
    rows=[j for j in range(len(p[0])) if any(c[j] for c in a)]
    if len(rows)!=2:
        return
    w=len(p)-p[-1][m-1]
    a=strip(a,rows)
    z=units(a)
    y=units(a[:-w])
    if not z or not y or z[1]<=y[1] or z[0]!=y[0]+w or z[0]<=len(a)-w:
        return
    # Require a new unit in each period. Its references in the next
    # period all move, including the first link to the previous unit.
    u=p[-1][m-1]
    if y[0]<u or any(0<x<u for c in a[-w:] for x in c):
        return
    return value(p,after_omega=True)


def low_chain(p):
    """In the tail (a,previous), keep the first link and lower all the rest."""
    if len(p)<2 or (m:=control(p[-1]))<3 or p[-1][m-1]!=len(p)-1:
        return
    head=expand(p,1)
    rows=[j for j in range(len(p[0])) if any(c[j] for c in head)]
    if len(rows)!=2:
        return
    q=strip(head,rows)
    if q[-1][0]>=len(p)-1 or q[-1][1]!=len(p)-1:
        return
    if rows[1]>=m-1:
        return
    return q+((len(q),0),(len(q)+1,len(q)+1))


def reset(p):
    """Each high reset copies the higher tag and erases just the low edge."""
    if len(p)!=3:
        return
    h=len(p[0])
    r=control(p[1])
    if r<=2 or control(p[-1])!=r or sum(p[1])!=2 or not p[1][0] or p[-1][r-1]!=1:
        return
    if p[-1][0] or sum(p[-1][1:r-1])!=2 or 2 not in p[-1][1:r-1]:
        return
    e=diagonal(2,2)
    a=times(times(e,e),((0,0),(1,0)))
    return tuple(c+(0,)*(h-2) for c in a)


def absorb(p):
    """Only low edges from the suffix enter a prefix containing only low cells."""
    if not p:
        return
    last=next((i for i,c in enumerate(p) if any(c[1:])),len(p))
    if last<2:
        return
    reach=len(p)+1
    for i in range(len(p)-1,0,-1):
        for t in p[i][1:]:
            if t:
                reach=min(reach,t)
        if 2<=i<=last and reach>i and any(0<c[0]<=i for c in p[i:]):
            yield i,tuple(tuple(t-i if t>i else 0 for t in c) for c in p[i:])
