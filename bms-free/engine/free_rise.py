"""An exact formula for periodic chains with arbitrary high row labels.

Each column has an edge to its predecessor in row 1 and optionally a
second one, again to the predecessor, in an arbitrary row. In the limit
of a periodic chain, insert a single low link before each strict rise
between positive row labels. Then forget all the high labels.
"""
from __future__ import annotations
from free_bms import Row,control,expand,parse,fmt
from parents import diagonal


def label(c,t):
    if c[0]!=t or sum(bool(x) for x in c[1:])>1 or any(x and x!=t for x in c[1:]):
        return None
    m=control(c)
    return m if m>1 else 0


def pattern(p):
    if len(p)<2 or any(p[0]) or not (m:=control(p[-1])) or m<2:
        return
    c=p[-1]
    if c[m-1]!=1:
        return
    h=len(c)
    a=tuple(label(d,i) for i,d in enumerate(p[1:-1],1))
    b=label(c[:m-1]+(0,)*(h-m+1),len(p)-1)
    if b is None or None in a:
        return
    return a+(b,)


def encode(colors,prev=0):
    out=[]
    for v in colors:
        if 0<prev<v:
            out.append(0)
        out.append(v)
        prev=v
    return tuple(out)


def path(colors,h=2,*,keep=False):
    return ((0,)*h,)+tuple((i,)+tuple(i if r==(v if keep else 2) and v else 0
                                         for r in range(2,h+1)) for i,v in enumerate(colors,1))


def controller(a):
    """Present the coded periodic stream. None means all links are double."""
    head=encode(a)
    cycle=encode(a,a[-1])
    if 0 not in cycle:
        return
    # The first traversal lacks the gap across the left boundary.
    split=cycle.index(0)
    seq=head+cycle[:split]+cycle[split:]+cycle[:split]
    u=2+len(head)+split
    q=path(seq)
    return q+((len(q),u),)


def solve(p: Row) -> Row | None:
    a=pattern(p)
    if not a:
        return
    q=controller(a)
    h=len(p[0])
    if not q:
        assert h>=3
        return ((0,)*h,(1,1,1)+(0,)*(h-3))
    from marked_fast import solve as marked
    return tuple(c+(0,)*(h-2) for c in marked(q).answer)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    a=pattern(p)
    if a:
        q=controller(a)
        print('period',a,'via',fmt(q) if q else 'diagonal')
        print(fmt(solve(p)))
    else:
        print('outside scope')
