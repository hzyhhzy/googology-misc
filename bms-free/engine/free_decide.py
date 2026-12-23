"""Compare N(P) with epsilon-zero for arbitrary two-row parent tables.

The decision calls no ordinal solver and has no exploration bound.
A second interface reports the low slots that can fire on a given
colour. See free-decide.zh-CN.md and free-equal.zh-CN.md.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import count
from typing import NamedTuple

from free_activity import last
from free_bms import Row,parse,validate
from free_box import Box
from free_frontier import earliest,start

Ids=frozenset[int]
EMPTY: Ids=frozenset()
# Slot numbers start at 1. This extra flag travels with them and says that
# the selected projection itself reaches epsilon-zero (free-slice.zh-CN.md).
BIG=0


class Program(NamedTuple):
    table: Row
    marks: Ids
    origin: tuple[int,...]  # original g=0 slot, zero denotes a private slot
    packets: Ids
    boundary: int           # length before the image of the last column

    def back(self,tags: Ids) -> Ids:
        return frozenset(self.origin[j] for j in tags if j==BIG or self.origin[j])


def opened(p: Row,marks: Ids=EMPTY,*,gap=False):
    """Drop the first column and expose low returns to it as marks.

    When gap=True a packet e D L_e replays the low letter interspersed
    with copies of a second mark D. Later references still enter at e.
    """
    q=[]
    origin=[0]
    addr=[0,0]
    chosen=set()
    hot=set()
    for i,(f,g) in enumerate(p[1:],2):
        a=len(q)+1
        if i in marks or f==1:chosen.add(a)
        q.append((addr[f],addr[g]))
        origin.append(1 if g==1 else i)
        addr.append(a)
        if g==1:
            hot.add(a)
            if gap:
                chosen.add(a+1)
                q.extend(((0,0),(a,0)))
                origin.extend((0,0))
    return Program(tuple(q),frozenset(chosen),tuple(origin),frozenset(hot),addr[-1]-1)


def passive(p: Row,marks: Ids):
    """Eliminate all high entrances into the last active first-colour prefix."""
    b=last(p)
    origin=list(range(len(p)+1))
    cut=len(p)-1
    while t:=max((g for _,g in p[b:] if 0<g<=b),default=0):
        q,addr=Box(p,t,b).run()
        chosen={addr[i] for i in marks}
        # Insert a private slot after b. Each replacement is a copy
        # of [t,b], including its old high root but with a new low head.
        source=origin[:b+1]+[0]
        inside=[i-t for i in marks if t<i<=b]
        for i,(_,g) in enumerate(p[b:],b+1):
            if g==t:
                source.extend(origin[t:b+1])
                source.append(0)
                chosen.update(addr[i]+d for d in inside)
            else:
                source.append(origin[i])
        cut=addr[cut+1]-1
        p,marks,origin=q,frozenset(chosen),source
    return Program(p,marks,tuple(origin),EMPTY,cut)


@lru_cache(32768)
def _flags(p: Row,m: Ids,b: int=0) -> Ids:
    """All activations to the right of b, plus BIG for a large increment."""
    if not m:return EMPTY
    out=set()
    for i in range(b+1,len(p)+1):
        out.update(_single(p[:i],frozenset(j for j in m if j<=i)))
    return frozenset(out)


@lru_cache(32768)
def _single(p: Row,m: Ids) -> Ids:
    if not m:return EMPTY
    n=len(p)
    f,g=p[-1]
    if not (f or g):return frozenset((n,)) if n in m else EMPTY
    a,r=earliest(p,n-1)
    start=a+int(r>1)
    if start>max(m):return EMPTY
    if a>1:
        # No later cell refers to an earlier column; leave only the
        # inherited part of column a and retain its slot number.
        q=((0,0),)+tuple((u-a+1 if u else 0,v-a+1 if v else 0) for u,v in p[a:])
        s=frozenset(j-a+1 for j in m if j>=start)
        return frozenset(i+a-1 if i else BIG for i in _single(q,s))
    if r>1:
        u=passive(p,m-{1})
        return u.back(_flags(u.table,u.marks,u.boundary))

    # The first colour grows. A high cut at 1 also uses the mixed
    # opening. Its last packet stands for the limiting replays.
    if (f,g)==(1,0):return _flags(p[:-1],m)|{n}
    q=opened(p)
    calls=_flags(q.table,q.marks)
    red=q.back(calls)|{1}
    if calls&q.packets:red=red|{BIG}
    if m=={1}:return red
    v=m-{1}
    u=opened(p,v,gap=True)
    added=_flags(u.table,u.marks,u.boundary)
    old=_flags(p[:-1],v-{n})
    carry=red if 1 in m or added&u.packets else EMPTY
    return old|u.back(added)|carry


def _step(p: Row,m: Ids) -> Ids:
    return _single(p,m)-{BIG}


def _events(p: Row,m: Ids,b: int=0) -> Ids:
    return _flags(p,m,b)-{BIG}


class Crossing(NamedTuple):
    first: int     # left end of a suffix reaching the threshold
    slots: Ids     # triggering original high sources


def triggers(p: Row):
    """Yield each target with a nonempty set of effective high sources."""
    if p and validate(p)!=2:raise ValueError('expected a two-row table')
    # Removing the first column repeatedly amounts to stripping off
    # successive prefixes. Test suffixes from the shortest to the longest.
    for a in range(len(p)-1,0,-1):
        packets=frozenset(i-a for i,(_,g) in enumerate(p[a:],a+1) if g==a)
        if not packets:continue
        marks=frozenset(i-a for i,(f,_) in enumerate(p[a:],a+1) if f==a)
        if not marks:continue
        q=tuple((max(0,f-a),max(0,g-a)) for f,g in p[a:])
        triggered=packets & _events(q,marks)
        if triggered:yield Crossing(a,frozenset(i+a for i in triggered))


def crossing(p: Row) -> Crossing | None:
    """Find the rightmost cut where the suffix reaches epsilon-zero."""
    return next(triggers(p),None)


def large(p: Row) -> bool:
    return crossing(p) is not None


def compare(p: Row) -> int:
    """Return -1, 0 or 1 according as the rank is below, equal to or above epsilon-zero."""
    answer=-1
    for _,sources in triggers(p):
        if min(sources)<len(p):return 1
        answer=0
    return answer


def witness(p: Row):
    """Return a replayable certificate, or None below epsilon-zero.

    At the shortest large prefix, the witness theorem guarantees that
    either the last column is live or some finite term is large again.
    Each accepted expansion decreases the actual tree rank.
    """
    from free_bms import expand
    from free_circuit import Certificate,direct,verify
    if not large(p):return None
    start=p
    steps=[]
    while True:
        for n in range(2,len(p)+1):
            if large(p[:n]):break
        p=p[:n]
        if w:=direct(p):
            cert=Certificate(tuple(steps),w.width,w.chain)
            assert verify(start,cert)
            return cert
        for k in count(1):
            q=expand(p,k)
            if large(q):break
        steps.append((n,k))
        p=q


def strict_witness(p: Row):
    """Certify a strict excess by exhibiting a circuit in a proper descendant."""
    from free_bms import expand
    from free_circuit import Certificate,verify
    if compare(p)<=0:return None
    for k in count():
        q=expand(p,k)
        if not large(q):continue
        w=witness(q)
        if k:w=Certificate(((len(p),k),)+w.steps,w.width,w.chain)
        assert verify(p,w) and (w.steps or w.width<len(p))
        return w


def _checked(p: Row,marks,b: int):
    if p and validate(p)!=2:raise ValueError('expected a two-row table')
    m=frozenset(marks)
    if not 0<=b<=len(p):raise ValueError('invalid boundary')
    if any(i<1 or i>len(p) or p[i-1][0] for i in m):
        raise ValueError('select positions with a zero low cell')
    return _flags(p,m,b)


def activated(p: Row,marks,b: int=0) -> Ids:
    """Roots of all low slots able to fire after a physical boundary b."""
    return _checked(p,marks,b)-{BIG}


def large_projection(p: Row,marks,b: int=0) -> bool:
    """Does the selected increment after b reach epsilon-zero?"""
    return BIG in _checked(p,marks,b)


@lru_cache(32768)
def _compare(p: Row,m: Ids,b: int=0) -> int:
    """Use the last nonzero step. Earlier contributions form a finite sum."""
    if BIG not in _flags(p,m,b):return -1
    for j in range(len(p),b,-1):
        q=p[:j]
        k=frozenset(i for i in m if i<=j)
        if k and start(q,j-1)<=max(k):
            if BIG in _flags(q[:-1],k-{j},b):return 1
            return _compare_last(q,k)
    raise AssertionError('a large increment has no positive step')


@lru_cache(32768)
def _compare_last(p: Row,m: Ids) -> int:
    """Precondition: this physical step contributes at least epsilon-zero."""
    n=len(p)
    f,g=p[-1]
    a,r=earliest(p,n-1)
    if a>1:
        q=((0,0),)+tuple((u-a+1 if u else 0,v-a+1 if v else 0) for u,v in p[a:])
        s=frozenset(j-a+1 for j in m if j>=a+int(r>1))
        return _compare_last(q,s)
    if r>1:
        u=passive(p,m-{1})
        return _compare(u.table,u.marks,u.boundary)
    if (f,g)==(1,0):return 1
    if g==1:
        # A single pulse after a new mark tests all copies below epsilon-zero.
        s=m|{1,n} if m!={1} else m
        return int(BIG in _flags(p[:-1]+((0,0),(f,0)),s))
    q=opened(p)
    xabove=bool(q.packets&_flags(q.table,q.marks)) or _compare(q.table,q.marks)>0
    if 1 in m and xabove:return 1
    if m=={1}:return 0
    v=m-{1}
    if BIG in _flags(p[:-1],v-{n}):return 1
    t=opened(p,v,gap=True)
    if _compare(t.table,t.marks,t.boundary)>0:return 1
    return int(xabove and bool(_flags(t.table,t.marks,t.boundary)&t.packets))


def compare_projection(p: Row,marks,b: int=0) -> int:
    """Compare any selected increment with epsilon-zero, including equality."""
    m=frozenset(marks)
    if BIG not in _checked(p,m,b):return -1
    return _compare(p,m,b)


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--marks',type=int,nargs='+')
    cli.add_argument('--boundary',type=int,default=0)
    cli.add_argument('--witness',action='store_true')
    a=cli.parse_args()
    try:
        p=parse(' '.join(a.columns))
        hits=list(triggers(p))
        sign='>' if any(min(w.slots)<len(p) for w in hits) else '=' if hits else '<'
        print(sign,'epsilon_0')
        for w in hits:print('suffix',w.first,'high sources',sorted(w.slots))
        if a.witness and hits:
            from free_circuit import describe
            cert=strict_witness(p) if sign=='>' else witness(p)
            print(*describe(p,cert),sep='\n')
        if a.marks:
            print('activated',sorted(activated(p,a.marks,a.boundary)))
            print('projection',('<','=','>')[compare_projection(p,a.marks,a.boundary)+1],'epsilon_0')
    except ValueError as err:
        cli.error(str(err))
