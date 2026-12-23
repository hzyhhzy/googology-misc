"""A complete first-row crossing move at the first nonstandard column.

Absolute parent addresses.  The move never increases the number of columns.
See marked-gap.zh-CN.md.  Optional checks reconstruct the short descents.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Row, chain, control, validate, relative, covers, standard,
                     compressed_path, replay_compressed, expand, parse, matrix_text)
from marked_link import Push, change
from marked_spans import spans, connected
from ordinary_general import locate


def descent(p: Row, target: Row):
    """A lexicographically smaller standard target can always be reached."""
    assert p > target and standard(target)
    path = compressed_path(target,p)
    assert path is not None and replay_compressed(p,target,path)==target
    return path


def shorten(p: Row, j: int, x: int):
    assert all(not j <= a < x for c in p[x-1:] for a in c)
    return p[:j-1]+relative(p[x-1:], x, j)


def no_uses(p: Row, j: int, x: int, k: int):
    """Check the block estimates of the gap deletion lemma at index k."""
    h = len(p[0])
    v = p[x-1][0]
    d = p[:j-1]
    assert 0 < v < j < x and p[j-1][0] < v
    assert all(not j <= a < x for c in p[x-1:] for a in c)
    y = d+(p[x-1],)
    b = d+((v,)+(0,)*(h-1),)
    steps = descent(b,p[:x-1])
    assert steps[0].width==j
    m = control(y[-1])
    u = y[-1][m-1]
    target = expand(p[:x],k)
    if m == 1:
        # Every extra sequence of L blocks can descend to a copy of the gap.
        l = 1 if steps[0].skip else steps[0].k
        top = expand(y,(l+1)*(k+1)-1)
        assert replay_compressed(expand(b,l),p[:x-1],
                                 compressed_path(p[:x-1],expand(b,l))) == p[:x-1]
    else:
        top = expand(y,k+2)
        l = 0
    w = j-u
    for i in range(k+1):
        pos = i*(l+1)*w
        at = j+pos
        assert covers(d,top[:at-1],(*range(1,u),*range(u+pos,at)))
        if m == 1:
            extra = (a+pos if a>=u else a for a in range(1,len(expand(b,l))+1))
            assert covers(expand(b,l),top,extra)
        else:
            assert connected(top,at,at+w)
            assert top[at-1][0]==v+pos
    # Check the concatenation with the longer spacing after replacing the extras.
    pieces = list(p[:u-1])
    for i in range(k+1):
        pos = i*(l+1)*w
        head = top[u-1+pos]
        if i and m>1:
            head = tuple(a+(i-1)*(x-j) for a in head[:m-1])+head[m-1:]
        pieces.append(head)
        pieces.extend(relative(p[u:x-1],u,u+i*(x-u)))
    assert tuple(pieces) == target


class Gap(NamedTuple):
    j: int               # beginning of the skipped range
    x: int               # violating column
    b: int               # first crossed tree with a later reference, or x
    t: int               # first kept component, if the root is replaced
    kind: str
    result: Row

    def verify(self, p: Row, k=1):
        j,x,b,t,kind,q = self
        v = p[x-1][0]
        assert standard(p[:x-1]) and v<j<x
        validate(q)
        assert q>p and len(q)<=len(p)
        if kind=='delete':
            no_uses(p,j,x,k)
            assert shorten(p,j,x)==q
            return
        if kind=='shield':
            op = Push(b,1,v,x,'shield')
            op.verify(p,k)
            r = op.apply(p)
        else:
            assert all(not b<a<t and (a!=b or not s)
                       for c in p[t-1:] for s,a in enumerate(c))
            r = p[:b-1]+((v,)+(0,)*(len(p[0])-1),)+relative_root(p[t-1:],t,b+1,b)
            descent(r[:b],p[:t-1])
            small = change(r,b,1,p[b-1][0])
            validate(small)
            assert covers(small,p,(*range(1,b+1),*range(t,len(p)+1)))
            op = Push(b,1,v,x-t+b+1,kind)
            op.verify(small,k)
            assert op.apply(small)==r
        if j<b:
            no_uses(r,j,b,k)
        assert shorten(r,j,b)==q


def relative_root(rest: Row, old: int, new: int, root: int):
    return tuple(tuple(new-1 if a==root else a if a<old else a-old+new
                       for a in c) for c in rest)


def crossing(p: Row, x: int | None = None):
    """If x is given, its preceding prefix must be standard."""
    if x is None:
        hit=locate(p)
        if hit is None:
            return
        x=hit[0]
    v=p[x-1][0]
    if v==0:
        return
    j=next((i for i in range(v+1,x) if p[i-1][0]<v),None)
    if j is None:
        return
    roots=set()
    for i in range(x+1,len(p)+1):
        for a in chain(p,i,0):
            if a<j:
                break
            if a<x and p[a-1][0]<j:
                roots.add(a)
                break
    if not roots:
        return Gap(j,x,x,x,'delete',shorten(p,j,x))
    b=min(roots)
    t,l=next((i,l) for i,l in spans(p,b) if i<=x<=l)
    if len(p[0])>1 and any(c[1]==b for c in p[t-1:]):
        q=shorten(change(p,b,1,v),j,b)
        return Gap(j,x,b,b,'shield',q)
    z=next(i for i in range(t,len(p)+1) if p[i-1][0]==b)
    assert z>x or z<x<l
    q=p[:j-1]+((v,)+(0,)*(len(p[0])-1),)+relative_root(p[t-1:],t,j+1,b)
    return Gap(j,x,b,t,'early' if x<z else 'active',q)


if __name__ == "__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("columns",nargs="+")
    args=parser.parse_args()
    p=parse(" ".join(args.columns))
    validate(p)
    op=crossing(p)
    if op:
        op.verify(p)
        print(op.kind,matrix_text(op.result))
    else:
        print("No first-row crossing at the first nonstandard column.")
