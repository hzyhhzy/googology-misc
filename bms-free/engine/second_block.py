"""Three rows. Compare with 000 111 110 333 and normalize up to this cut.

References are absolute, one-based parent addresses, never numerical depths.
The positional decision itself needs neither search nor ordinal arithmetic.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, validate, parse, fmt, expand, diagonal, standard
from layers import Unit, following
from segments import Computation
from words import EMPTY


H=diagonal(3,2)
B=following(H)


def skeleton(d: Row):
    """Two-row exterior. A 3-peak at u becomes a weight H attached at u."""
    return tuple((r,0) if r else (p,q) for p,q,r in d)


def plan(a: Row):
    return tuple(Unit(r,0,H) if r else Unit(p,q) for p,q,r in a)


def shadow(a: Row,*,coloured=False,verify=True):
    if not a:
        return EMPTY if coloured else ()
    colours={i:-i for i,c in enumerate(a,1) if not c[0]} if coloured else None
    job=Computation(plan(a),3,colours,verify=verify)
    return job.word() if coloured else job.scalar()


class Witness(NamedTuple):
    kind: str
    peak: int
    other: int
    path: tuple[int,...]
    sources: tuple[int,...]


class Profile(NamedTuple):
    floor: int
    path: tuple[int,...]
    sources: tuple[int,...]
    earlier: int=0


class Access:
    """The active positions A(t) in a fixed two-row prefix."""
    def __init__(self,two: Row):
        self.two=two
        self.last=[0]*(len(two)+1)
        self.high=self.last.copy()
        for i,(p,q) in enumerate(two,1):
            if p:
                self.last[p]=i
            if q:
                self.last[q]=self.high[q]=i

    def active(self,t):
        """Linear stack, also remove heads of closed intervals and singletons."""
        stack=[]
        n=len(self.two)
        mask=[0]*(n-t+2)
        for i in range(t,n+1):
            p=self.two[i-1][0]
            a=i
            tail=0
            while t<=p<a:
                old,other=stack.pop()
                tail=max(tail,self.last[a],other)
                a=old
            stack.append((a,tail))
            if t<a and max(tail,self.high[a])<=i:
                mask[a-t]+=1
                mask[i-t+1]-=1
        level=0
        for i in range(t,n+1):
            level+=mask[i-t]
            if not level:
                yield i


def profile(d: Row,u: int):
    """Start at u and follow all arrows v -> s. Stop if an old weight is exposed."""
    T=skeleton(d)
    access=Access(T)
    previous={u:(0,0)}
    def result(x,earlier=0):
        path=[]
        sources=[]
        t=x
        while t:
            path.append(t)
            t,w=previous[t]
            if t:
                sources.append(w)
        return Profile(x,tuple(reversed(path)),tuple(reversed(sources)),earlier)

    floor=u
    for v in range(u,0,-1):
        if v not in previous:
            continue
        floor=v
        for w in access.active(v):
            if d[w-1][2]:
                return result(v,w)
            s=T[w-1][1]
            if 0<s<v:
                previous.setdefault(s,(v,w))
    return result(floor)


def routed_plan(a: Row):
    """Equivalent plan below B. All weighted non-addresses now target low slots."""
    if large(a):
        raise ValueError('requires rank strictly below the second block')
    return tuple(Unit(profile(a[:i],c[2]).floor,0,H) if c[2] else Unit(*c[:2])
                 for i,c in enumerate(a))


def witness(a: Row):
    """One local obstruction or a later edge which will duplicate one."""
    for e,c in enumerate(a,1):
        u=c[2]
        if not u:
            continue
        rt=profile(a[:e-1],u)
        if rt.earlier:
            return Witness('earlier',e,rt.earlier,rt.path,rt.sources)
        for i in range(e+1,len(a)+1):
            if rt.floor<a[i-1][0]<=e:
                return Witness('later',e,i,rt.path,rt.sources)
    return None


def large(a: Row):
    return witness(a) is not None


def compare(a: Row):
    if not a:
        return -1
    if validate(a)!=3:
        raise ValueError('expected three rows')
    return int(large(expand(a,1))) if large(a) else -1


def normalize(a: Row):
    side=compare(a)
    if side:
        if side>0:
            return None
        y=shadow(a)
        assert standard(y) and y<B
        return y
    return B


def colours(a: Row):
    """Boundary cases may have passive subwords, so handle equality separately."""
    if not a:
        return EMPTY
    side=compare(a)
    if side<0:
        return shadow(a,coloured=True)
    if side>0:
        return None
    import rootcore as core
    # Every recursive problem has rank <= B. A limit leaf with rank B is uniform.
    return core.colours(a,normalize)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('columns',nargs='+')
    parser.add_argument('--witness',action='store_true')
    parser.add_argument('--roots',action='store_true')
    args=parser.parse_args()
    a=parse(' '.join(args.columns))
    s=compare(a)
    print('rank',{-1:'<',0:'=',1:'>'}[s],fmt(B))
    if args.witness:
        print('witness',witness(a))
        if s>0:
            print('witness in [1]',witness(expand(a,1)))
    b=normalize(a)
    print('UNKNOWN' if b is None else fmt(b))
    if args.roots and b is not None:
        w=colours(a)
        for i,r in sorted(w.counts.items(),reverse=True):
            print(-i,fmt(r))
