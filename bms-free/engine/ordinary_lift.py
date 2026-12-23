"""Lift a common higher suffix through an adjacent lower core.
Uses extended splitting, optionally after a subtree-prefix insertion.
"""
from parents import Row,control,natural,depths
from ordinary_repeat import add_before
from surgery import split_at


def lifts(p: Row):
    for u in range(1,len(p)):
        c,v=p[u-1:u+1]
        d=control(c)
        if not d or d>=control(v):
            continue
        t=v.count(u)
        if not t or t>d:
            continue
        w=c[:t]+v[t:]
        if w[:d]!=c[:d] or not w[d]:
            continue
        if any(u in col[t+1:] for col in p[u+1:]):
            continue
        if u+1<len(p) and p[u+1][0]==u+1:
            q=p[:u-1]+(w,)+p[u:]
            if natural(depths(q))==q and split_at(q,u,t,retain=d)==add_before(p,u+1,u+1):
                yield q,'repeat-lift'
        else:
            q=p[:u-1]+(w,)+tuple(tuple(y-int(y>u+1) for y in col) for col in p[u+1:])
            if natural(depths(q))==q and split_at(q,u,t,retain=d)==p:
                yield q,'merge-lift'
