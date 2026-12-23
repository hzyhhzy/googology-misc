"""Split third-row calls under a hereditary path condition.

For the rooted case this also yields an arbitrary-width limit rule.
See free-cone.zh-CN.md. All position arguments are one-based.
"""
from __future__ import annotations

from free_bms import Row, expand, marked, parse, fmt, validate
from free_triple import box2, O, G, K


D=(2,2,1)
BOUND=(O,K,D,(3,0,0))


def cones(p: Row) -> bool:
    """For each high target t, its middle subtree is closed down to t on row 1."""
    if not p or len(p[0])!=3:
        return False
    for t in {h for f,g,h in p if h}:
        inside={t}
        for i,(f,g,h) in enumerate(p[t:],t+1):
            if g in inside:
                if f not in inside:
                    return False
                inside.add(i)
            elif h==t:
                return False
    return True


def split(p: Row, chosen=None) -> Row:
    """The caller checks cones(p), or just the two paths for a terminal split."""
    q=[]
    a=[0]
    for i,(f,g,h) in enumerate(p,1):
        b=len(q)+1
        a.append(b)
        if h and (chosen is None or i in chosen):
            q.extend(((a[f],a[g],0),(b,b,a[h])))
        else:
            q.append((a[f],a[g],a[h]))
    return tuple(q)


def peel(p: Row, chosen=None) -> Row | None:
    """Split, then use one middle-row box for each needed earlier site."""
    if not cones(p):
        return
    q=split(p,chosen)
    for a in range(len(q)-1,1,-1):
        if q[a][:2]!=(a,a) or not q[a][2]:
            continue
        if z:=box2(q,a,a+1):
            q=z
    return q


def rooted(p: Row) -> bool:
    return bool(p and len(p[0])==3 and all(f==h==1 and g for f,g,h in p[1:]))


def groups(p: Row):
    """Closed form after peeling a rooted table. Return also each head position."""
    assert rooted(p)
    a=[0,1]
    labels=[[],[]]
    q=[O]
    targets={g for f,g,h in p}
    for i,(f,g,h) in enumerate(p[1:],2):
        b=len(q)+1
        a.append(b)
        q.extend((G,(b,b,1)))
        for t in labels[g]:
            q.extend(((t,0,0),(b,b,1)))
        labels.append(labels[g]+[len(q)+1])
        if i in targets:
            q.append(O)
    return tuple(q),a


def tree_upper(q: Row,a: list[int]) -> Row:
    """An ordinary tree dominating the peeled marked table, with row-2 leaves."""
    base=set(a)
    v=1
    r=[O]
    for i,c in enumerate(q[1:],2):
        if c==O or i in base:
            r.append((v,1,1))
            v=i
        else:
            r.append((v,v,1))
    return tuple(r)


def limit(p: Row) -> Row | None:
    """Top cut with the same middle target and an unbounded rooted chain."""
    if not p or len(p[0])!=3:
        return
    f,t,u=p[-1]
    if not (1<t==u and f==1 and all(x<=1 and z<=1 for x,y,z in p[:-1])):
        return
    if p[t-1][2]!=1:
        return
    # Each new seam is (1, previous seam, 1), even for a wider period.
    while t>1:
        x,t,z=p[t-1]
        if not (x==z==1 and t):
            return
    return BOUND


def reduce(p: Row) -> Row | None:
    if not p or len(p[0])!=3 or marked(p) or not any(c[2] for c in p):
        return
    if q:=peel(p):
        if marked(q):
            return q


if __name__=='__main__':
    import sys
    p=parse(" ".join(sys.argv[1:]))
    validate(p)
    if a:=limit(p):
        print('limit',fmt(a))
    elif q:=reduce(p):
        print('marked',fmt(q))
    else:
        print('OUTSIDE')
