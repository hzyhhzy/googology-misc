"""Which steps add occurrences of a specified set of low zero cells?"""
from __future__ import annotations

from free_bms import Row,validate,fmt,parse


def screens(p: Row,r: int,marks: frozenset[int]):
    """High addresses inside [1,r] that would not expose a marked low cell."""
    safe=set()
    for t in range(1,r+1):
        if any(j in marks or 0<p[j-1][0]<t for j in range(t+1,r+1)):
            continue
        if all(not (0<g<t) or g in safe for f,g in p[t-1:r]):
            safe.add(t)
    return safe


def scan(p: Row,marked=(1,)):
    """Return the last contributing column for every nonempty prefix."""
    marks=frozenset(marked)
    if p and (len(p[0])!=2 or any(v<1 or v>len(p) or p[v-1][0] for v in marks)):
        raise ValueError("expected a two-row table and low zero indices")
    r=0
    safe=None
    for i,(f,g) in enumerate(p,1):
        if i in marks or 0<f<=r:
            r=i
            safe=None
        elif 0<g<=r:
            if safe is None:
                safe=screens(p,r,marks)
            if g not in safe:
                r=i
                safe=None
        yield r


def last(p: Row,marked=(1,)) -> int:
    return next(reversed(tuple(scan(p,marked))),0)


def changes(p: Row,marked=(1,)):
    return tuple(i for i,t in enumerate(scan(p,marked),1) if i==t)


def term(p: Row,k: int,marked=(1,)):
    """Propagate low labels under genuine copying, including the seam."""
    from free_bms import expand
    q=expand(p,k)
    n=len(p)
    colors=set(marked)
    f,g=p[-1]
    u=g or f
    out=colors-{n}
    if u:
        for j in range(1,k+1):
            a=u+j*(n-u)
            if (n if g else u) in colors:
                out.add(a)
            out.update(a+i-u for i in colors if u<i<n)
    return q,frozenset(out)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    print({i:changes(p,(i,)) for i,(f,g) in enumerate(p,1) if not f})
