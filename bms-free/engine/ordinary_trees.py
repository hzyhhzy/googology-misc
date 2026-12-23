"""Ordinary forests whose heads all have one target and whose positive
controls weakly decrease down each first-row branch. Absolute addresses.
"""
from __future__ import annotations
from parents import Row, control, depths, natural, standard, validate
from ordinary_order import canonical


def scan(p: Row,*,check=True):
    """Remove smaller preceding siblings bottom-up. Flat keys avoid recursion."""
    if check:
        validate(p)
        if natural(depths(p))!=p:
            raise ValueError('ordinary parent addresses required')
    n=len(p)
    if not n:return ()
    h=len(p[0])
    levels=[0]
    children=[[] for _ in range(n+1)]
    for i,c in enumerate(p,1):
        a=c[0]
        d=control(c)
        if (d and c[:d]!=(a,)*d) or levels[a] and d>levels[a]:
            return None
        levels.append(d)
        children[a].append(i)

    # Encode a tree by a positive start (d+1) and one zero at each close.
    # Equal opening heights compare their child lists lexicographically.
    keys=[None]*(n+1)
    for a in range(n,-1,-1):
        keep=[]
        for i in children[a]:
            while keep and keys[keep[-1]]<keys[i]:
                keep.pop()
            keep.append(i)
        if a:
            keys[a]=(levels[a]+1,)+tuple(z for i in keep for z in keys[i])+(0,)
        for i in children[a]:
            keys[i]=None
        children[a]=keep

    out=[]
    todo=[(0,i) for i in reversed(children[0])]
    while todo:
        a,i=todo.pop()
        d=levels[i]
        out.append((a,)*d+(0,)*(h-d))
        todo.extend((len(out),j) for j in reversed(children[i]))
    q=tuple(out)
    if check:
        assert standard(q) and canonical(q)
    return q
