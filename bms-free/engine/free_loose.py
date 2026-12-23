"""Opening with 0 as well as 1 in a layer's high slot.

Either a light hierarchy, or its first local high reception. See free-loose.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from free_bms import Row,fmt,parse,validate
from free_fan import o
from free_forest import FIRST,Tree
from free_open import E,EPS,finish,regularize
from free_open_nested import tree,spans,ONE,O,count
from free_colour import Position,start,syntax,play
from free_words import selected
from arithmetic import times,times_power
from functools import lru_cache
from parents import standard


class Eval(NamedTuple):
    projection: tuple
    all: tuple
    route: str


def group(p: Row,t: Tree,d: Row,reader=None):
    head=t.first
    kids={z.first:z for z in t.children}
    data=[Position(0,start(d if p[head-1][1] else ONE),False)]
    address={0:0,1:0,head:1}
    i=head+1
    while i<=t.end:
        f,g=p[i-1]
        if child:=kids.get(i):
            packet=(reader or read_layer)(p,child,d)
            if packet is None:
                return
            j=child.end
        else:
            packet=None if g==head else start(d if g else ONE)
            j=i
            address[i]=len(data)+1
        data.append(Position(address[f],packet,f==1))
        i=j+1
    return tuple(data)


def light(c):
    if c and (intervals:=spans(tuple(a.slot() for a in c))) is not None:
        w,blocks=syntax(c,intervals)
        return play(w,blocks,c[0].data)


def read_layer(p: Row,t: Tree,d=E):
    return light(group(p,t,d))


def fill(p,b):
    return p[:b-1]+tuple((f or 1,g) for f,g in p[b-1:])


def measure(packet,include):
    v=selected(packet.word,lambda _:True,2) if include else count(packet.word,O)
    return regularize(o.read_standard(v))


@lru_cache(5000)
def test(p,b=2):
    if not (t:=tree(p,b,coloured=True,plain=True)):
        return
    c=group(p,t,E)
    if not c:
        return
    q=fill(p,b)
    if z:=light(c):
        v=measure(z,p[b-1][0])
        r=measure(z if q==p else read_layer(q,t),True)
        return Eval(v,r,'light')
    f,g=p[-1]
    if g!=b or f<b or c[-1].data is not None:
        return
    new=c[:-1]+(Position(c[-1].f,start(ONE),False),)
    if not (last:=light(new)):
        return
    z=light(c[:-1])
    assert z
    v=measure(z,p[b-1][0])
    if last.state.x>=E:
        return Eval(FIRST if v else (),FIRST,'first-large')
    if f!=b:
        return
    r=measure(z if q==p else light(group(q,t,E)[:-1]),True)
    return Eval(o.mul(v,EPS) if v else (),o.mul(r,EPS),'first-small')


def apply(v: tuple,x: Row):
    a=o.read_standard(x)
    if o.level(v) and o.cmp(o.support(v,1),EPS)>=0:
        assert len(v)==1
        return o.encode(o.collapse(a,v,1,EPS,verify=True))
    return finish(v,a)


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (z:=test(p,b)):
        return apply(z.projection,x)


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not n or not (z:=test(p,b)) or z.projection!=z.all:
        return
    a=z.projection
    if not o.level(a):
        return times_power(n,o.encode(a))
    if not x and n<E:
        x=ONE
    if not x:
        return
    y=apply(a,x)
    assert x<y and standard(y)
    return times(n,y)


def same(p,b=2):
    return (a:=test(p,b)) is not None and a.projection==a.all


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if t:=test(p):
        print(t.route,o.show(t.projection),o.show(t.all))
        z=solve(p)
        print('X',fmt(red(p)),'N',fmt(z) if z else 'UNKNOWN')
    else:
        print('OUTSIDE')
