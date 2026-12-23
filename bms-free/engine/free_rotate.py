"""Cyclic shifts of a live period. The two streams interleave by prefix."""
from __future__ import annotations
from free_bms import Row, control, expand, move


def options(p: Row, *, lower=False):
    """Yield the new table, new pivot and new controller row.

    The first column at the new pivot may refer back across the cut.
    Only the crossing rows of this column must be placed below the
    new controller. Other crossings would invalidate the shift.
    """
    if not p or not (m:=control(p[-1])):
        return
    n=len(p)
    u=p[-1][m-1]
    h=len(p[0])
    left=min((v for v in p[-1][:m-1] if u<=v),default=n)
    for b in range(n-1,u,-1):
        c=p[b-1]
        if b<=left:
            s=1+max((r for r,v in enumerate(c,1) if u<=v),default=0)
            if s<=h and (not lower or s<m):
                ctrl=move(c[:s-1],u,n-u)+(b,)+(0,)*(h-s)
                q=expand(p,1,limit=n-1+b-u)+(ctrl,)
                yield q,b,s
        left=min(left,min((v for v in c if u<=v),default=n))
        if left==u:
            break


def private(p: Row, *, lower=True):
    for i in range(len(p),1,-1):
        c=p[i-1]
        m=control(c)
        if not m or lower and m<2:
            continue
        u=c[m-1]
        if any(u<x<=i or x==u and r>m for t in p[i:] for r,x in enumerate(t,1)):
            continue
        for q,b,s in options(p[:i],lower=lower):
            yield q+tuple(move(t,i+1,len(q)-i) for t in p[i:]),f'rotate({i},{b},{s})'
