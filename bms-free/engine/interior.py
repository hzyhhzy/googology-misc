"""Descent at a column with limited incoming edges, even with later controls on both sides.

Uses marked parent tables.  See interior.zh-CN.md.  For a reduction sequence
which preserves a prefix, a suffix may be carried along completely untouched
provided it refers only to that prefix or to itself.
"""
from __future__ import annotations
from parents import Row, control, expand, covers, validate, standard


def splice(p: Row,a: int,b: int,v: Row,*,head=False):
    """Replace the inclusive interval [a,b] by v with final absolute addresses."""
    delta=len(v)-(b-a+1)
    if any(a+int(head)<=y<=b for c in p[b:] for y in c):
        raise ValueError('outside reference to the replaced portion')
    return p[:a-1]+v+tuple(tuple(y+delta if y>b else y for y in c) for c in p[b:])


def descend(p: Row,x: int,k: int):
    if not 1<=x<=len(p):
        raise ValueError('invalid address')
    m=control(p[x-1])
    if any(x in c[m:] for c in p[x:]):
        raise ValueError('incoming edge too high')
    q=splice(p,x,x,expand(p[:x],k)[x-1:],head=bool(k and m))
    validate(q)
    return q


def move(p: Row,a: int,b: int,v: Row):
    """Replace a standard prefix through b by a smaller one ending with v."""
    if not 1<=a<=b<=len(p):
        raise ValueError('invalid interval')
    dst=p[:a-1]+v
    if not (dst<=p[:b] and standard(dst) and standard(p[:b])):
        raise ValueError('expected two ordered standard prefixes')
    return splice(p,a,b,v)


def meet(p: Row,x: int,k: int,j: int):
    """Construct the commutation/weakening for a final expansion of index j.

    In p do an interior expansion of index k at x < len(p).  In the proof
    this is the change at issue.  In the induction step, expanding the last
    column first leads to several smaller instances of the very same rule.
    Return the successive intermediate triples (input, actual, desired) and
    the images. Indices k,j are unrestricted, including zero.
    """
    n=len(p)
    if not 1<=x<n or k<0 or j<0:
        raise ValueError('invalid test')
    validate(p)
    s=descend(p,x,k)
    v=expand(p,j)
    target=expand(s,j)
    step=control(p[-1])
    d=p[-1][step-1] if step else n
    gap=n-d
    copies=j if d<=x else 0
    m=control(p[x-1])
    u=p[x-1][m-1] if m else x
    w=(x-u)*k
    delta=w-1
    checks=[]
    for t in range(copies,-1,-1):
        col=x+t*gap
        index=x+t*(gap+delta)
        # Only the part from d onwards was translated in this copy.
        def unshift(y):
            if y>=d+t*(gap+delta):
                return y-t*delta
            if x==d and t and y>=index-gap-delta:
                return y-(t-int(y==index-gap-delta))*delta
            return y
        part=tuple(tuple(map(unshift,c)) for c in target[index-1:index-1+w])
        small=splice(v,col,col,part,head=bool(w))
        large=descend(v,col,k)
        pos=list(range(1,col))
        for b in range(k if m else 0):
            start=col+b*((x-u)+(t*gap if u<d<=x else 0))
            for q in range(u,x):
                pos.append(start+q-u+(t*gap if u<d<=q<x else 0))
        pos.extend(range(col+len(large)-len(v)+1,len(large)+1))
        validate(small)
        assert covers(small,large,pos),(x,k,j,t,small,large,pos)
        checks.append((v,large,small,tuple(pos)))
        v=small
    assert v==target
    return checks
