"""Erase a strictly smaller sibling using a descent which preserves the prefix.

Parent addresses required.  The certificate can use a nonstandard prefix.
The proof also treats references to the retained sibling and its children.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, compressed_path, replay_compressed, control, expand
from flex import incoming, permitted, cover_at
from ordinary_order import ends
from interior import splice


class Erasure(NamedTuple):
    start: int
    retained: int
    through: int
    result: Row


def reaches(bigger: Row,smaller: Row,*,verify=False):
    """Sufficient also for nonstandard source and destination."""
    if not bigger>smaller:
        return False
    path=compressed_path(smaller,start=bigger,count=verify)
    if path is None:
        return False
    if verify:
        assert replay_compressed(bigger,smaller,path)==smaller
    return True


def fixed_embedding(a: Row,z: Row,b: int,*,verify=False,budget=1500):
    """Match [b,end] with the prefix before b fixed. Sufficient, search bounded."""
    deg=incoming(a)
    im=list(range(b))
    assert a[:b-1]==z[:b-1]
    def more(i):
        nonlocal budget
        if i>len(a):
            return True
        required=tuple(im[y] for y in a[i-1])
        for v in range(im[-1]+1,len(z)-(len(a)-i)+1):
            budget-=1
            if budget<0:
                return False
            if permitted(z,v,deg[i],required):
                im.append(v)
                if more(i+1):
                    return True
                im.pop()
        return False
    if more(b):
        if verify:
            assert cover_at(a,z,im[1:])
        return tuple(im[1:])
    return None


def via_cover(large: Row,small: Row,b: int,*,verify=False):
    """A covered image of the first tree inside a still active approximation."""
    if len(large)>b and fixed_embedding(small,large[:-1],b,verify=verify):
        return True
    x=large[-1]
    m=control(x)
    if not m or m==1 and (len(large)==b or x[0]==b):
        return False
    k=len(small)-b+2
    return fixed_embedding(small,expand(large,k),b,verify=verify) is not None


def erase(p: Row,*,verify=False,covers=True):
    """All adjacent pairs and all usable prefixes of the second sibling."""
    last=ends(p)
    for b in range(1,len(p)):
        c=last[b]+1
        if c>len(p) or p[c-1][0]!=p[b-1][0]:
            continue
        small=p[:c-1]
        q=splice(p,b,c-1,())
        if not covers and q<=small:
            continue
        gap=c-b
        for e in range(c,last[c]+1):
            larger=q[:e-gap]
            if reaches(larger,small,verify=verify) or (
                    covers and via_cover(larger,small,b,verify=verify)):
                yield Erasure(b,c,e,q)
                break


def prune(p: Row):
    while (v:=next(erase(p),None)) is not None:
        p=v.result
    return p
