"""After the last large local high increase in a two-row fan.

Every suffix position can point to 0, 1 or the local head in the high row.
The low row can also point to any earlier ordinary suffix position.
See free-late.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from free_bms import Row,parse,fmt,validate
from free_fan import o
from free_forest import Tree
from free_loose import group,fill
from free_open_high import difference
from free_open_nested import ONE
from free_response import counts
from free_stable import Count,BASE,play,total
from free_weighted import scan
from parents import standard


def flat(p: Row,b=2):
    return 1<b<=len(p) and len(p[0])==2 and all(
        (f<=1 or f>=b) and g in (0,1,b) for f,g in p[b-1:])


@lru_cache(16384)
def boundary(p: Row,b=2):
    if not flat(p,b):
        return
    c=group(p,Tree(b,len(p),()),BASE)
    pulses=scan(c)[0]
    if len(pulses)>1:
        last=pulses[-1]
        if last.value>=BASE:
            j=last.index+b-1
            assert all(f<=b or f>j for f,g in p[j:])
            return j,last.value


def actions(p,b,j,reader=counts):
    old=Count((),())
    out=[]
    for i in range(j,len(p)+1):
        now=reader(p[:i],Tree(b,i,()))
        r=difference(old.raw,now.raw)
        a=difference(old.formal,now.formal)
        assert len(r)<=1 and len(a)<=1 and bool(r)==bool(a)
        assert o.level(a) or a==r
        assert o.cmp(o.support(now.formal,1),o.eps(now.raw))<=0
        out.append((r,a,i==j or p[i-1][1]==1))
        old=now
    return tuple(out)


@lru_cache(8192)
def profile(p: Row,b=2):
    edge=boundary(p,b)
    if edge and edge[1]>BASE:
        return actions(p,b,edge[0])


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (steps:=profile(p,b)):
        return o.encode(play(steps,o.read_standard(x)))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not n or not x or not (y:=red(p,b,x)):
        return
    if red(fill(p,b),b,x)!=y:
        return
    a=total(n,x,y)
    assert standard(a) and a>=y
    return a


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if a:=red(p):
        for i,(r,v,s) in enumerate(profile(p),boundary(p)[0]):
            print(i,o.show(r),o.show(v),'strict' if s else '')
        print('X',fmt(a))
        n=solve(p)
        print('N',fmt(n) if n else 'UNKNOWN')
    else:
        print('OUTSIDE')
