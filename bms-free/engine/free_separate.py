"""Interpret an arbitrary colour projection of a fan as low returns.

Covers every two-row table with high parents at most 2 in which address
one is never a low parent, or is never a high parent.
"""
from __future__ import annotations
from functools import lru_cache
from arithmetic import plus,log_head,head,times_power
from free_box import Box
from free_bms import Row,parse,fmt,validate
from free_fan import fan,o
from free_fan_length import rounded,omega,ONE
from free_flexible import length
from free_open_high import difference
from free_weighted import projection
from parents import standard


def diff(a,b):
    return o.encode(difference(o.read_standard(a),o.read_standard(b)))


def read(n,q,v):
    if not q:return plus(n,v)
    assert head(q)==q and head(v)==v
    if q==ONE:
        assert v==ONE
        return times_power(n,ONE)
    return omega(max(plus(log_head(n),q),rounded(log_head(v),q)))


@lru_cache(8192)
def summary(p,marks):
    z=projection(p,marks=marks-{1})
    m=length(z) if 1 in marks else z.state.n
    v=length(projection(p))
    return m,v


def attach(p: Row,marks,n=ONE):
    """Read all selected low zeros of p as calls to the very first column."""
    if not fan(p):return
    marks=frozenset(marks)
    old=before=()
    for j in range(1,len(p)+1):
        a,b=summary(p[:j],frozenset(i for i in marks if i<=j))
        n=read(n,diff(old,a),diff(before,b))
        old,before=a,b
    return n


def low(p: Row,b,n):
    if not n or not 1<b<=len(p) or len(p[0])!=2:return
    if any((1<f<b or g not in (0,b)) for f,g in p[b-1:]):return
    q=tuple((f-b+1 if f>=b else 0,int(bool(g))) for f,g in p[b-1:])
    m=frozenset(i for i,(f,g) in enumerate(p[b-1:],1) if f==1)
    return attach(q,m,n)


def solve(p: Row):
    if len(p)<2 or len(p[0])!=2 or any(g>2 for f,g in p):return
    if not any(g==1 for f,g in p):
        return low(p,2,ONE)
    if not any(f==1 for f,g in p):
        q=Box(p,1,1).result()
        q=tuple((max(0,f-1),max(0,g-1)) for f,g in q[1:])
        ans=plus(ONE,low(q,2,ONE))
        assert standard(ans)
        return ans


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    a=solve(p)
    print(fmt(a) if a else 'OUTSIDE')
