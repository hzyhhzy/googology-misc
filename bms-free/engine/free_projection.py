"""Track selected low-zero origins through finite changes of coordinates.

The two-row routines return ordinals as standard tables. A failed method
returns None. See free-projection.zh-CN.md for the hypotheses on each move.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import plus
from free_bms import Row,fmt,parse,validate
from free_words import EMPTY,selected
from free_scan import Obstruction,projection as scanned
from free_local import boundary
from free_box import Box
from free_fill import choices
from free_peel import failures
from free_visible import reach
from free_activity import last
from free_low_layers import projection as layered_low
from free_separate import diff
import free_next_zeta as free_cutoff
import free_projective


@lru_cache(4096)
def word(p: Row):
    """Use a private negative letter instead of each zero in row one."""
    w=EMPTY
    for i in range(len(p),0,-1):
        c=p[i-1]
        z=c if c[0] else (-i,)+c[1:]
        w=boundary(i,z,w)
        if isinstance(w,Obstruction):return
    assert all(c[0]<0 and not any(c[1:]) for c in w.letters)
    return w


def local(p: Row,marks):
    if not p or not marks:return ()
    if (w:=word(p)) is not None:
        return selected(w,lambda c:-c[0] in marks,len(p[0]))


def transport(box: Box,marks,change=None):
    """Return exactly the marked low zeros, including those inside new copies."""
    p,a,b=box.p,box.a,box.b
    q,first=box.run() if change is None else change
    out={first[i] for i in marks}
    rest={i-a for i in marks if a<i<=b}
    if rest:
        for i in range(b+1,len(p)+1):
            if p[i-1][-1]==a:
                out.update(first[i]+j for j in rest)
    return q,frozenset(out)


def peel(p: Row,marks):
    """Mirror the existing peel order without losing a controller's low colour."""
    while True:
        yield p,marks
        bad=failures(p)
        if not bad:return
        a=max(bad)[0]
        b=reach(p,a,len(p)+1)
        if any(t==a and i<=b for t,i in bad):return
        p,marks=transport(Box(p,a,b),marks)


def filled(p: Row,marks):
    while (op:=next((w for w in choices(p) if w.start not in marks),None)):
        p=op.apply(p)
    return p


@lru_cache(32768)
def simple(p: Row,m: frozenset[int]):
    if not m:return ()
    if len(p[0])==2:
        from free_signal import project,visible,length
        if v:=project(p,m-{1}):
            return length(v) if 1 in m else v.state.n
        if (v:=visible(p,m)) is not None:return v
        from free_band_colours import projection as layered
        if (v:=layered(p,m)) is not None:return v
        if (v:=layered_low(p,m)) is not None:return v
        if (v:=free_projective.projection(p,m)) is not None:return v
    if (v:=scanned(p,m)) is not None:return v
    return local(p,m)


@lru_cache(32768)
def count(p: Row,m: frozenset[int]):
    """Assumes valid addresses and a subset of physical low zeros."""
    if not m:return ()
    if len(p[0])!=2:return simple(p,m)
    r=last(p,m)
    if r<len(p):return count(p[:r],m)
    if (v:=simple(p,m)) is not None:return v
    if m=={1} or len(m)==sum(not f for f,g in p):
        from free_band import state
        if s:=state(p):
            return s.x if m=={1} else s.n
    # At an independent cut the two source words concatenate literally.
    start=len(p)
    for i in range(len(p),1,-1):
        start=min(start,*(u or len(p) for u in p[i-1]))
        if start>=i:
            t=frozenset(j for j in m if j<i)
            left=count(p[:i-1],t)
            if left is not None:
                q=tuple(tuple(u-i+1 if u else 0 for u in c) for c in p[i-1:])
                right=count(q,frozenset(j-i+1 for j in m-t))
                if right is not None:return plus(left,right)
            break
    for q,t in peel(p,m):
        if q!=p and (v:=simple(q,t)) is not None:return v
        z=filled(q,t)
        if z!=q and (v:=simple(z,t)) is not None:return v


def increments(p: Row,m: frozenset[int],read=count):
    """Split mixed marks by the physical increment theorem."""
    if not m:return ()
    if len(p[0])!=2:return read(p,m)
    result=()
    old={j:() for j in m}
    for i in range(1,len(p)+1):
        inc=()
        for j in m:
            if j<=i:
                v=read(p[:i],frozenset((j,)))
                if v is None:return
                inc=max(inc,diff(old[j],v))
                old[j]=v
        result=plus(result,inc)
    return result


def projection(p: Row,marks,*,complete_small=True):
    validate(p)
    m=frozenset(marks)
    if any(i<1 or i>len(p) or p[i-1][0] for i in m):
        raise ValueError("select low zero cells by their one-based column numbers")
    v=count(p,m)
    if v is None and len(m)>1:
        v=increments(p,m)
    if v is None and complete_small and p and len(p[0])==2:
        return free_cutoff.projection(p,m)
    return v


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("columns",nargs="+")
    cli.add_argument("--marks",nargs="+",type=int,required=True)
    a=cli.parse_args()
    p=parse(" ".join(a.columns))
    v=projection(p,a.marks)
    print('UNKNOWN' if v is None else fmt(v) if v else "0")
