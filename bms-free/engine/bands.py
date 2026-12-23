"""Compare any marked h-row table with powers of the h-row seed.

For h=3 the reduction to the two-row coloured scanner gives a full algorithm
through Lambda_3^omega. Higher h needs only the corresponding lower-row
coloured problem for a strict subcritical input.
"""
from __future__ import annotations
from typing import NamedTuple
from functools import lru_cache
from parents import (Row, parse, fmt, validate, control, standard,
                     expand, diagonal)
from words import EMPTY, Word, letter, repeat, join, chain_words, length
from arithmetic import exp_omega, times_power, times
from partial import pad
from segments import colour_two


class Peak(NamedTuple):
    first: int
    last: int
    depth: int


class Failure(NamedTuple):
    first: int
    last: int
    later: int
    row: int
    target: int


class Profile(NamedTuple):
    height: int
    peaks: tuple[Peak,...]
    depth: int
    violation: Failure | None


def profile(a: Row, h: int | None=None) -> Profile:
    """Linear over the physical cells. An incoming first-row edge at first is legal."""
    n=len(a)
    if h is None:
        if not n:
            raise ValueError('supply height for the empty table')
        h=len(a[0])
    if h<2 or n and len(a[0])!=h:
        raise ValueError('height must be at least two and match the table')
    incoming=[(0,0,0)]*(n+1)
    upper=[(0,0,0)]*(n+1)
    for i,c in enumerate(a,1):
        for j,t in enumerate(c,1):
            if t:
                incoming[t]=(i,j,t)
                if j>1:
                    upper[t]=(i,j,t)
    components=[]
    peaks=[]
    fail=None
    depth=0
    for i,c in enumerate(a,1):
        l,d,last=i,0,(0,0,0)
        while c[0] and c[0]<l:
            left,degree,tail=components.pop()
            d=max(d,degree)
            last=max(last,incoming[l],tail)
            l=left
        if c[-1]:
            d+=1
            depth=max(depth,d)
            peaks.append(Peak(l,i,d))
            t=max(last,upper[l])
            if not fail and t[0]>i:
                fail=Failure(l,i,*t)
        components.append((l,d,last))
    return Profile(h,tuple(peaks),depth,fail)


def compare(row: Row, power: int | None=None, *, h=None) -> int:
    """Compare rank with Lambda_h^power. None denotes omega. Return -1, 0 or 1."""
    if not row:
        return -1
    validate(row)
    data=profile(row,h)
    if power is None:
        if not data.violation:
            return -1
        return 1 if profile(expand(row,2),data.height).violation else 0
    if type(power) is not int or power<0:
        raise ValueError('a nonnegative integer or None is required')
    if power==0:
        return int(len(row)>1)
    if data.violation or data.depth>power:
        return 1
    if data.depth<power:
        return -1
    first=next(p for p in data.peaks if p.depth==power)
    return int(first.last<len(row))


def boundary(h: int,power: int | None=None) -> Row:
    if h<2:
        raise ValueError('need height at least two')
    s=diagonal(h,2)
    one=s[:1]
    if power is None:
        return exp_omega(times_power(s,one))
    if type(power) is not int or power<0:
        raise ValueError('a nonnegative integer or None is required')
    if not power:
        return one
    return exp_omega(times(s,diagonal(h,1)*power))


def substitute(w: Word,labels: dict[int,Word],h: int):
    @lru_cache(None)
    def visit(t):
        if t is EMPTY:
            return EMPTY
        if t.kind=='letter':
            return labels[next(iter(t.counts))]
        if t.kind=='join':
            return join(visit(t.left),visit(t.right))
        return repeat(visit(t.left),pad(t.power,h))
    return visit(w)


def factor(a: Row,data: Profile | None=None):
    """Return the (h-1)-row skeleton and a word for each of its roots."""
    if data is None:
        data=profile(a)
    if data.violation:
        raise ValueError('an interval has a forbidden incoming edge')
    h=data.height
    high=diagonal(h,2)
    pieces=[]
    it=iter(data.peaks)
    event=next(it,None)
    for i,c in enumerate(a,1):
        if not c[0]:
            pieces.append((i,i,letter(-i,h)))
        if event is not None and event.last==i:
            body=[]
            while pieces and pieces[-1][0]>=event.first:
                k,b,w=pieces.pop()
                body.append(w)
            assert body and k==event.first
            pieces.append((k,i,repeat(chain_words(reversed(body)),high)))
            event=next(it,None)
    mapping={0:0}
    labels={}
    out=[]
    roots=iter(pieces)
    slot=next(roots,None)
    i=1
    while i<=len(a):
        mapping[i]=len(out)+1
        if slot and slot[0]==i:
            _,end,w=slot
            out.append((0,)*(h-1))
            labels[-len(out)]=w
            i=end+1
            slot=next(roots,None)
        else:
            c=a[i-1]
            assert c[0] and not c[-1]
            out.append(tuple(mapping[v] for v in c[:-1]))
            i+=1
    return tuple(out),labels


def colours(row: Row,lower=None):
    """All strict subcritical tables when h<=3. A callback may do higher cases."""
    if not row:
        return EMPTY
    h=validate(row)
    if h<=2:
        return colour_two(row)
    data=profile(row)
    if data.violation:
        return None
    a,labels=factor(row,data)
    w=lower(a) if lower is not None else colours(a)
    if w is None:
        return None
    return substitute(w,labels,h)


def normalize(row: Row,lower=None):
    """Return a standard form through the boundary, or None outside this method."""
    if not row:
        return ()
    h=validate(row)
    if h<2:
        return length(colour_two(row))
    c=compare(row)
    if not c:
        return boundary(h)
    if c>0:
        return None
    w=colours(row,lower)
    if w is None:
        return None
    z=length(w)
    assert standard(z) and z<boundary(h)
    return z


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns',nargs='+')
    p.add_argument('--power',type=int)
    args=p.parse_args()
    x=parse(' '.join(args.columns))
    k=args.power
    cmp=compare(x,k)
    print('rank',{-1:'<',0:'=',1:'>'}[cmp],
          'Lambda_'+str(len(x[0]))+'^'+('omega' if k is None else str(k)))
    print(profile(x))
    b=normalize(x)
    print('UNKNOWN' if b is None else fmt(b))
