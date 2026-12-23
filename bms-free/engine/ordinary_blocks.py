"""High columns with a closed second-row ancestor interval in numerical BM4.

Functions ending in _plan and the predicates take *parent addresses*.
Use ordinary.normalize for numerical BM4 I/O.
"""
from __future__ import annotations

from parents import Row, control, standard, natural, depths
from layers import Unit
from segments import Computation


def block(h: int, label: tuple[int,...]) -> Row:
    """B(r1,...,rs) in absolute parent-address notation; B() is one root."""
    out = [(0,)*h]
    prev = h
    for r in label:
        if not 3 <= r <= prev:
            raise ValueError('need weakly decreasing entries from [3,h]')
        if len(out) > 1:
            out.append((1,1)+(0,)*(h-2))
        out.append((len(out),)*r+(0,)*(h-r))
        prev=r
    return tuple(out)


def upgrade(label, r):
    i=len(label)
    while i and label[i-1]<r:
        i-=1
    return label[:i]+(r,)


def labels(p: Row):
    """Read one interval at each peak. The input must be ordinary."""
    if not p or len(p[0])<3:
        return {}
    n=len(p)
    z=[0]
    last1=[0]*(n+1)
    last3=[0]*(n+1)
    for i,c in enumerate(p,1):
        z.append(z[c[1]] if c[1] else i)
        last1[c[0]]=i
        last3[c[2]]=i
    slots={}
    for e,c in enumerate(p,1):
        r=control(c)
        if r<3:
            continue
        d=z[e]
        if last3[d]>e or any(last1[x]>e for x in range(d+1,e+1)):
            return None
        best=()
        for j in range(d,e):
            if j in slots:
                stop,t=slots.pop(j)
                assert stop<e
                best=max(best,t)
        slots[d]=(e,upgrade(best,r))
    return slots


def peak_plan(p: Row,*,assume_ordinary=False):
    """Two-row plan, root colours and the final set of peak labels or None."""
    if not assume_ordinary and natural(depths(p))!=p:
        return None
    slots=labels(p)
    if slots is None:
        return None
    out=[]
    colours={}
    pos={0:0}
    i=1
    while i<=len(p):
        c=p[i-1]
        s,q=c[0],c[1] if len(c)>1 else 0
        if not s:
            colours[len(out)+1]=-i
        pos[i]=len(out)+1
        j,t=slots.get(i,(i,()))
        val=block(len(c),t) if t else ()
        assert not val or (not q and standard(val))
        assert control(c)<=2
        out.append(Unit(pos[s],pos[q],val))
        i=j+1
    return tuple(out),colours,slots


def scalar(p: Row,*,assume_ordinary=False):
    if not p:
        return ()
    data=peak_plan(p,assume_ordinary=assume_ordinary)
    if data is None:
        return None
    return Computation(data[0],len(p[0])).scalar()


def colours(p: Row,*,assume_ordinary=False):
    if not p:
        from words import EMPTY
        return EMPTY
    data=peak_plan(p,assume_ordinary=assume_ordinary)
    if data is None:
        return None
    return Computation(data[0],len(p[0]),data[1]).word()

def omega(h=3):
    """Limit of B(3,...,3)."""
    if h<3:
        raise ValueError('height >= 3')
    return block(h,(3,3))+((3,)+(0,)*(h-1),)


def omega_compare(p: Row,*,assume_ordinary=False):
    """Compare an ordinary input with the first omega limit of these blocks."""
    if not assume_ordinary and natural(depths(p))!=p:
        raise ValueError('not an ordinary table')
    if not p or max(map(control,p))<3:
        return -1
    if max(map(control,p))>3:
        return 1
    if labels(p) is not None:
        return -1
    from parents import expand
    return 1 if labels(expand(p,2)) is None else 0
