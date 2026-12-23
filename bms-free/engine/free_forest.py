"""Count the first colour of a nested family of two-row fans.

All subtrees talk to the original first column by high edges, and to
their parent by the low slot of the subtree's first column.
"""
from __future__ import annotations
from dataclasses import dataclass

from free_bms import Row, validate, parse, fmt
from arithmetic import times,log_head
from free_fan_length import State
from free_fan import o,KAPPA
from parents import standard

LAMBDA=o.regular(2)
FIRST=o.collapse(KAPPA,LAMBDA,2,o.ONE,verify=True)


@dataclass(frozen=True)
class Tree:
    first: int
    end: int
    children: tuple[Tree,...]


def tree(p: Row,b: int=2):
    """Try to parse p[b..] as one sector, uniquely grouping high targets."""
    n=len(p)
    if not 1<b<=n or len(p[0])!=2 or p[b-1]!=(1,1):
        return
    last={}
    heads=set()
    for i,(f,g) in enumerate(p[b-1:],b):
        if i>b and (0<f<b or 1<g<b):
            return
        if g>1:
            heads.add(g)
        for a in f,g:
            last[a]=i

    def subtree(u):
        if p[u-1][1]!=1:
            return
        v=n if u==b else last[u]
        children=[]
        i=u+1
        while i<=v:
            f,g=p[i-1]
            if 0<f<u or g not in (0,1,u):
                return
            if i in heads:
                t=subtree(i)
                if not t:
                    return
                children.append(t)
                v=max(v,t.end)
                i=t.end+1
            else:
                v=max(v,last.get(i,i))
                i+=1
        return Tree(u,v,tuple(children))
    return subtree(b)


class Sweep:
    """A local first-colour scan at level 1, using a level-2 formal opening."""
    def __init__(self,b):
        self.first=b
        self.cells={}

    def enter(self,i,f,w,rigid):
        token={f:w} if f else {}
        carry=token
        for t in reversed(self.cells):
            old=self.cells[t]
            if t in carry:
                carry={v:o.mul(c,carry[t]) for v,c in old.items()}
                self.cells[t]=carry
            elif carry:
                for v,c in carry.items():
                    old[v]=o.add(old.get(v,()),c)
        if rigid:
            self.cells[i]=token.copy()
        return carry.get(self.first,())


def weight(p: Row,t: Tree):
    """Formal external weight of a tree. Its own initial low parent is ignored."""
    b=t.first
    kids={u.first:u for u in t.children}
    low,high=Sweep(b),Sweep(b)
    x=KAPPA
    i=b+1
    while i<=t.end:
        f,g=p[i-1]
        if (u:=kids.get(i)):
            raw=opened=weight(p,u)
        elif g==b:
            raw,opened=o.ONE,LAMBDA
        else:
            raw=opened=KAPPA if g else o.ONE
        r=low.enter(i,f,raw,not u)
        a=high.enter(i,f,opened,not u)
        assert bool(a)==bool(r)
        if o.level(a)<2:
            assert r==a
            x=o.mul(x,r)
        else:
            y=o.maximum(x,o.eps(r)) if g==b else x
            x=o.collapse(y,a,2,r,verify=True)
        i=u.end+1 if u else i+1
    return x


def red(p: Row,b=2,x=None):
    """Given the red count x of p[:b-1], return the new red count, when applicable."""
    validate(p)
    t=tree(p,b)
    if not t:
        return
    if x is None:
        if b!=2:
            raise ValueError('missing initial count')
        r=o.ONE
    else:
        r=o.read_standard(x)
    a=o.collapse(r,weight(p,t),1,o.ONE,verify=True)
    ans=o.encode(a)
    assert standard(ans)
    return ans


def truncate(t: Tree):
    """Truncate the last physical column, preserving the packet structure."""
    j=t.end-1
    children=tuple(u if u.end<=j else truncate(u)
                   for u in t.children if u.first<=j)
    return Tree(t.first,j,children)


def light(p,t):
    return o.cmp(weight(p,t),FIRST)<0 and all(light(p,u) for u in t.children)


def active(p: Row,t: Tree):
    """Last step increases the outer weight. Check all hidden subtrees as well."""
    if t.first==t.end:
        return True
    m=weight(p,t)
    old=weight(p,truncate(t))
    return o.cmp(old,m)<0 and (o.cmp(m,FIRST)>=0 or all(light(p,u) for u in t.children))


def value(p: Row,b=2,n=None,x=None):
    """At a final active step, determine the whole rank from the prefix data."""
    t=tree(p,b)
    if not t or not active(p,t):
        return
    if n is None and b==2:
        n=p[:1]
    if not n:
        return
    if x is None and n<((0,0),(1,1)):
        x=p[:1]  # any positive count under epsilon zero has the same kernel
    if x is None:
        return
    e=red(p,b,x)
    a=times(n,e)
    return State(a,e,log_head(a))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    t=tree(p)
    if not t:
        print("OUTSIDE")
    else:
        print(t)
        print("weight",o.show(weight(p,t)))
        print("red",fmt(red(p)))
