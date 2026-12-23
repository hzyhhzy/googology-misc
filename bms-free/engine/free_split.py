"""Disjoint target sets let us overlay two contiguous row ranges, exactly.

Each column supplies a lower instruction and, when needed, a separate
upper instruction. See free-split.zh-CN.md for the idle dummy issue.
"""
from __future__ import annotations
from dataclasses import dataclass
from free_bms import Row,control,expand,validate,parse,fmt,compact_rows


def cuts(p: Row):
    h=len(p[0]) if p else 0
    for s in sorted(range(1,h),key=lambda s:abs(h-2*s)):
        low={a for c in p for a in c[:s] if a}
        high={a for c in p for a in c[s:] if a}
        if not low&high:
            yield s


@dataclass(frozen=True)
class Projection:
    result: Row
    low: tuple[int,...]
    high: tuple[int,...]


def project(p: Row,s: int):
    if not p or not 0<s<len(p[0]):
        raise ValueError('split must have two nonempty sides')
    high={a for c in p for a in c[s:] if a}
    h=max(s,len(p[0])-s)
    l=[0]
    u=[0]
    q=[]
    for j,c in enumerate(p,1):
        if any(t in high for t in c[:s]):
            raise ValueError('there is a common positive target')
        l.append(len(q)+1)
        q.append(tuple(l[t] for t in c[:s])+(0,)*(h-s))
        if j in high or any(c[s:]):
            u.append(len(q)+1)
            q.append(tuple(u[t] for t in c[s:])+(0,)*(h-len(c)+s))
        else:
            u.append(0)
    return Projection(tuple(q),tuple(l),tuple(u))


def options(p: Row):
    for s in cuts(p):
        yield compact_rows(project(p,s).result),s


def streams(p: Row):
    """Present a projected periodic limit by another last controller if possible."""
    if not p or not (m:=control(p[-1])):
        return
    own=set(cuts(p))
    h=len(p[0])
    u=p[-1][m-1]
    n=len(p)
    w=n-u
    for s in cuts(expand(p,2)):
        if s in own:
            continue
        a=project(expand(p,6),s)
        words=a.result
        size=len(words[0])
        # The two initial physical blocks may have different decorations.
        # All blocks numbered 2 and above have the same pattern.
        i=a.low[n+w]
        r=a.low[n+2*w]-i
        assert r>0
        for b in range(i,i+r):
            head=words[b-1]
            seam=words[b+r-1]
            k=1+max((j for j,(x,y) in enumerate(zip(head,seam),1) if x!=y),default=0)
            depth=max(k,size)
            if depth>h:
                continue
            q=tuple(c+(0,)*(depth-size) for c in words[:b+r-1])
            q+=(seam[:k-1]+(b,)+(0,)*(depth-k),)
            z=expand(q,2)
            if all(c==d+(0,)*(depth-size) for c,d in zip(z,words)):
                assert len(z)<=len(words)
                yield compact_rows(q),s,b


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    for q,s in options(p):
        print(s,fmt(q))
