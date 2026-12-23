"""The exact prefix cells available to a suffix, at arbitrary height.

One-based positions and rows.  At a cut through a column only the rows
at or above the cutting row are inherited.  See free-frontier.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import plus,translate,units
from free_bms import Row,control,expand,parse,validate

Cell=tuple[int,int]


def paths(p: Row,b: int):
    """Map each accessible cut (target,row) into [1,b] to one witness.

    A witness lists the physical cells to read successively.  All but the
    first will be read in a copy.  Each new target is strictly earlier.
    """
    if not 0<=b<=len(p):raise ValueError("prefix length out of range")
    route={}
    agenda=[]
    def add(a,r,i,prev):
        if (a,r) not in route:
            route[a,r]=prev+((i,r),)
            agenda.append((a,r))
    for i in range(b+1,len(p)+1):
        for r,a in enumerate(p[i-1],1):
            if 0<a<=b:add(a,r,i,())
    while agenda:
        a,r=agenda.pop()
        start=route[a,r]
        for s in range(r,len(p[a-1])+1):
            t=p[a-1][s-1]
            if t:add(t,s,a,start)
        for j in range(a+1,b+1):
            for s,t in enumerate(p[j-1],1):
                if 0<t<a:add(t,s,j,start)
    return route


@lru_cache(32768)
def earliest(p: Row,b: int) -> Cell:
    """Least inherited prefix cell in linear time, without storing paths."""
    if not 0<=b<=len(p):raise ValueError("prefix length out of range")
    if not p or not b or b==len(p):return b+1,1
    inf=len(p[0])+1
    row=[inf]*(b+1)
    def offer(cut,i,lo=1):
        for r in range(lo,inf):
            v=p[i-1][r-1]
            if 0<v<cut and r<row[v]:row[v]=r
    for i in range(b+1,len(p)+1):offer(b+1,i)
    prev=b
    ans=b+1,1
    for a in range(b,0,-1):
        if row[a]==inf:continue
        ans=a,row[a]
        # Old non-head positions have already offered every target <a.
        for j in range(a+1,prev+1):offer(a,j)
        offer(a,a,row[a])
        prev=a
    return ans


def start(p: Row,b: int):
    """Earliest low position that may be read from the prefix."""
    a,r=earliest(p,b)
    return a+(r>1)


def origins(p: Row,b: int):
    """Exactly the physical low zeros occurring after the cut."""
    return frozenset(i for i in range(start(p,b),len(p)+1) if not p[i-1][0])


def scan(p: Row,marked=(1,)):
    marks=frozenset(marked)
    if p and any(i<1 or i>len(p) or p[i-1][0] for i in marks):
        raise ValueError("expected low zero cells")
    current=lastmark=0
    for i in range(1,len(p)+1):
        if i in marks:lastmark=i
        if start(p[:i],i-1)<=lastmark:current=i
        yield current


def last(p: Row,marked=(1,)):
    return next(reversed(tuple(scan(p,marked))),0)


def trace(p: Row,route: tuple[Cell,...],end: int):
    """Truncate, then repeatedly take first terms with the given widths.

    The last operation copies through 'end' from the original prefix.
    """
    pos=route[0][0]
    q=p[:pos]
    widths=[pos]
    shift=0
    for j,(i,r) in enumerate(route):
        assert len(q)==i+shift
        while control(q[-1])>r:
            q=expand(q,1,limit=len(q))
            widths.append(len(q))
        a=p[i-1][r-1]
        assert a and control(q[-1])==r and q[-1][r-1]==a
        t=route[j+1][0] if j+1<len(route) else end
        assert a<=t<len(q)
        shift=len(q)-a
        q=expand(q,1,limit=t+shift)
        widths.append(len(q))
    return tuple(widths),shift


def trim(p: Row,b: int):
    """Two smaller tables with the same relative word (renamed colours)."""
    a,r=earliest(p,b)
    if a>b:return (),translate(p[b:],-b)
    q=((0,)*len(p[0]),)+translate(p[a:],1-a)
    assert all(v>=0 for c in q for v in c)
    return q[:b-a+1],q


def diff(a: Row,c: Row):
    """Ordinal left difference, at any common height."""
    if not a:return c
    if a>c:raise ValueError("no ordinal left difference")
    j=0
    for x,y in zip(units(a),units(c)):
        if x!=y:break
        j+=len(y)
    out=translate(c[j:],-j)
    assert plus(a,out)==c
    return out


def join(p: Row,read):
    """For a proper cut the right calculation ignores an earlier interval."""
    # It suffices to use the rightmost cut. Further cuts are optional.
    for b in range(len(p)-1,1,-1):
        a,r=earliest(p,b)
        if a==1:break
        q,t=trim(p,b)
        z=read(t)
        if not z:continue
        u=read(q) if q else ()
        if u is None:continue
        if v:=read(p[:b]):
            return plus(v,diff(u,z)),b,a


if __name__=='__main__':
    import sys
    p=parse(' '.join(sys.argv[1:]))
    validate(p)
    for i in range(1,len(p)+1):
        print(i,earliest(p[:i],i-1),sorted(origins(p[:i],i-1)))
