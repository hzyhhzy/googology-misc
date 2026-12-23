"""Split an overlapping row by retaining the first lower target along it.

An upper cut may rewrite the middle pointer. If all upper edges preserve
its eventual lower target, both parts of the split have a consistent cut.
"""
from __future__ import annotations
from free_bms import Row,compact_rows,parse,validate,fmt,control,expand
from free_split import Projection


def ends(p: Row,s: int,upper):
    d=[0]
    for c in p:
        t=c[s-1]
        d.append(d[t] if t in upper else t)
    return tuple(d)


def valid(p: Row,s: int,upper):
    d=ends(p,s,upper)
    return 0 not in upper and all(
        not any(t in upper for t in c[:s-1]) and
        all(not t or (t in upper and d[i]==d[t]) for t in c[s:])
        for i,c in enumerate(p,1))


def least(p: Row,s: int):
    lower={t for c in p for t in c[:s-1] if t}
    upper={t for c in p for t in c[s:] if t}
    if lower&upper:return
    while True:
        d=ends(p,s,upper)
        new={max(d[i],d[t]) for i,c in enumerate(p,1) for t in c[s:]
             if t and d[i]!=d[t]}
        if lower&new:return
        if not new:return frozenset(upper)
        assert new.isdisjoint(upper) and 0 not in new
        upper.update(new)


def choices(p: Row):
    if not p:return
    h=len(p[0])
    for s in sorted(range(2,h),key=lambda s:abs(h+1-2*s)):
        if (u:=least(p,s)) and any(c[s-1] in u for c in p):
            yield s,u


def project(p: Row,s: int,upper):
    assert valid(p,s,upper),(p,s,upper)
    h=max(s,len(p[0])-s+1) if p else s
    d=ends(p,s,upper)
    used={t for c in p for t in c if t in upper}
    l=[0]
    u=[0]
    q=[]
    for i,c in enumerate(p,1):
        l.append(len(q)+1)
        q.append(tuple(l[t] for t in c[:s-1])+(l[d[i]],)+(0,)*(h-s))
        t=c[s-1]
        if t in upper or any(c[s:]) or i in used:
            u.append(len(q)+1)
            q.append((u[t] if t in upper else 0,)+tuple(u[a] for a in c[s:])+(0,)*(h-len(c)+s-1))
        else:
            u.append(0)
    return Projection(tuple(q),tuple(l),tuple(u))


def options(p: Row):
    for s,u in choices(p):
        yield compact_rows(project(p,s,u).result),s


def term(p,s,upper,k):
    a=expand(p,k)
    m=control(p[-1])
    t=p[-1][m-1] if m else len(p)
    w=len(p)-t
    u={i for i in upper if i<len(p)}
    u.update(i+j*w for i in upper if t<=i<len(p) for j in range(1,k+1))
    return project(a,s,u)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    for s,u in choices(p):
        print('row',s,'upper',sorted(u),'end',ends(p,s,u)[1:])
        print(fmt(project(p,s,u).result))
