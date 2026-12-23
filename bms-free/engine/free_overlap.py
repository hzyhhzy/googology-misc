"""Split a middle row of instructions between the adjacent groups.

Unlike free_split, a pivot in row s can be represented by the last
row in the lower group or by the first row in the upper group.
"""
from __future__ import annotations
from free_bms import Row,validate,parse,fmt,compact_rows,control,expand
from free_rows import schedule
from free_split import Projection


def choices(p: Row):
    if not p or len(p[0])<3:
        return
    h=len(p[0])
    possible=None
    for s in sorted(range(2,h),key=lambda s:abs(h+1-2*s)):
        low={x for c in p for x in c[:s-1] if x}
        high={x for c in p for x in c[s:] if x}
        mid={c[s-1] for c in p if c[s-1]}
        if low&high or not (low&mid and high&mid):
            # One ordinary disjoint cut is then enough.
            continue
        if possible is None:
            possible=schedule(p).possible
        pending=list(high&mid)
        while pending:
            t=pending.pop()
            for j,r in possible[t]:
                if r==s and (v:=p[j-1][s-1]) not in high:
                    high.add(v)
                    pending.append(v)
        if not high&low:
            yield s,frozenset(high)


def project(p: Row,s: int,high):
    h=max(s,len(p[0])-s+1) if p else s
    l=[0]
    u=[0]
    q=[]
    used={t for c in p for t in c if t in high}
    for i,c in enumerate(p,1):
        a=c[s-1]
        assert all(x not in high for x in c[:s-1])
        assert all(not x or x in high for x in c[s:])
        b=a in high
        l.append(len(q)+1)
        q.append(tuple(l[t] for t in c[:s-1])+(0 if b else l[a],)+(0,)*(h-s))
        if b or any(c[s:]) or i in used:
            u.append(len(q)+1)
            q.append((u[a] if b else 0,)+tuple(u[t] for t in c[s:])+(0,)*(h-len(c)+s-1))
        else:
            u.append(0)
    return Projection(tuple(q),tuple(l),tuple(u))


def options(p: Row):
    for s,high in choices(p):
        yield compact_rows(project(p,s,high).result),s


def term(p,s,high,k):
    a=expand(p,k)
    m=control(p[-1])
    t=p[-1][m-1] if m else len(p)
    x=len(p)-t
    colour={j for j in high if j<len(p)}
    colour.update(i+j*x for j in range(1,k+1) for i in high if t<=i<len(p))
    return project(a,s,colour)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    for s,high in choices(p):
        print(s,sorted(high),fmt(project(p,s,high).result))
