"""Compare a relative first-colour count with its next epsilon number.

No restriction on two-row parent addresses. See free-threshold.zh-CN.md.
The coloured projection is a separate, partially implemented subproblem.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import next_epsilon, times, times_power, log_head, head
from free_bms import Row,parse,fmt,validate
from free_frontier import diff
from parents import diagonal,standard


def admissible(p: Row):
    if not p or len(p[0])<2:return False
    if len(p[0])==2:return True
    exposed={i for i,c in enumerate(p,1) if c[1]==1}
    return all(not (i in exposed and any(c[2:])) and
               all(v!=1 and v not in exposed for v in c[2:])
               for i,c in enumerate(p,1))


class Opened(NamedTuple):
    table: Row
    marks: frozenset[int]
    edge: tuple[int,...]  # lengths through each old position (1-based)

    def part(self,b):
        n=self.edge[b]
        return self.table[:n],frozenset(i for i in self.marks if i<=n)


def opening(p: Row,d: Row):
    """Remove column 1 and replace every high return by a d-packet."""
    if not admissible(p) or not d or len(d[0])!=len(p[0]) or not standard(d) or head(d)!=d:
        raise ValueError("need a suitable table and a same-height standard principal weight")
    addr=[0,0]
    out=[]
    marks=set()
    edge=[0,0]
    for c in p[1:]:
        a=len(out)+1
        if c[0]==1:marks.add(a)
        out.append(tuple(addr[v] for v in c))
        if c[1]==1:
            out.extend(tuple(t+a-1 if t else 0 for t in u) for u in d[1:])
        addr.append(a)
        edge.append(len(out))
    return Opened(tuple(out),frozenset(marks),tuple(edge))


def join(o: Opened,b: int,read,*,total=False):
    def get(i):
        q,m=o.part(i)
        if not q:return ()
        if total:m=frozenset(j for j,c in enumerate(q,1) if not c[0])
        if not m:return ()
        return read(q,m)
    before=get(b)
    if before is None:return
    after=get(-1)
    if after is not None:return diff(before,after)


class Comparison(NamedTuple):
    limit: Row
    count: Row
    relation: int
    answer: Row | None


def compare(x: Row,count: Row):
    e=next_epsilon(x)
    if count<e:return Comparison(e,count,-1,times_power(x,count))
    if count==e:return Comparison(e,count,0,e)
    return Comparison(e,count,1,None)


def probe(p: Row,b: int,x: Row,read):
    if not admissible(p) or not (1<=b<=len(p)) or not x:return
    c=join(opening(p,next_epsilon(x)),b,read)
    if c is not None:return compare(x,c)


def total(n: Row,x: Row,s: Comparison,z: Row | None):
    """Return a proved rank if the two projections squeeze it."""
    if s.answer and z is not None:
        if s.relation==0 and z==s.limit:return times(n,s.limit)
        if s.relation<0 and s.count==z:return times_power(n,s.count)


class Step(NamedTuple):
    raw: Row
    floor: Row
    base: Row | None
    changes: bool | None
    answer: Row | None


def step(p: Row,x: Row,read):
    """Last two-row step. Even for a variable count we get a lower bound.

    The base is only used to certify variation. If the next epsilon number
    is too small, a larger principal weight can be used instead.
    """
    if not x or len(p)<2 or len(p[0])!=2:return
    b=len(p)-1
    one=diagonal(2,1)
    r=join(opening(p,one),b,read)
    if r is None:return
    y=times_power(x,r)
    if not r or not any(g==1 for _,g in p):return Step(r,y,None,False,y)
    e=next_epsilon(x)
    d=e if r<e else next_epsilon(r)
    c=join(opening(p,d),b,read)
    if c is None:return Step(r,y,None,None,None)
    if c==r:return Step(r,y,d,False,y)
    assert c>=d
    if d==e and c==e:return Step(r,e,d,True,e)
    # A nonconstant step must end at an epsilon number. It may coincide
    # with r if r itself is an epsilon number and the step is ordinary.
    if r>=e and r==log_head(r) and p[-1][1]!=1:
        return Step(r,r,d,True,None)
    bottom=next_epsilon(e) if d==e else d
    return Step(r,bottom,d,True,None)


@lru_cache(16384)
def red(p: Row):
    """Use existing colour algorithms only. No call back into free_solver."""
    if not admissible(p):return
    from free_projection import projection
    v=probe(p,1,diagonal(len(p[0]),1),projection)
    if v:return v.answer


if __name__=='__main__':
    from argparse import ArgumentParser
    from free_projection import projection
    from free_solver import normalize,simple_red
    arg=ArgumentParser(description=__doc__)
    arg.add_argument("columns",nargs="+")
    arg.add_argument("--boundary",type=int,default=1)
    ns=arg.parse_args()
    p=parse(' '.join(ns.columns))
    validate(p)
    b=ns.boundary
    if not admissible(p) or not 1<=b<len(p):arg.error("invalid input or boundary")
    if not (a:=normalize(p[:b])) or not (x:=simple_red(p[:b],a.answer)):
        print('UNKNOWN prefix')
    else:
        e=next_epsilon(x)
        q=opening(p,e)
        s=probe(p,b,x,projection)
        print('X0',fmt(x),'E',fmt(e))
        print('opened',fmt(q.table),'marks',sorted(q.marks),'cut',q.edge[b])
        if s:
            print('M',fmt(s.count) or '0')
            print('X',('= '+fmt(s.answer)) if s.answer else '> '+fmt(e))
            z=join(q,b,projection,total=True)
            if z is not None:
                print('Z',fmt(z) or '0')
                n=total(a.answer,x,s,z)
                if n:print('N',fmt(n))
        else:print('UNKNOWN projection')
