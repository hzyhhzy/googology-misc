"""Nested fans whose first local high reception follows a large head count.

At each layer the head can have high slot zero. See free-primed.zh-CN.md.
"""
from functools import lru_cache

from arithmetic import times,times_power
from free_bms import Row,fmt,parse,validate
from free_colour import E,ONE,evaluate,tree,selected
from free_loose import group,fill
from free_open_high import lift
from free_open import finish
from free_fan import o


def layer(p,t,d=E):
    return evaluate(group(p,t,d,layer),o.read_standard(d))


@lru_cache(8192)
def projection(p: Row,b=2,d=E):
    t=tree(p,b,coloured=True,plain=True)
    if t and (a:=layer(p,t,d)):
        return selected(a.word,lambda _:True,2) if p[b-1][0] else a.state.n


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (v:=projection(p,b)) is not None:
        return finish(lift(o.read_standard(v)),o.read_standard(x))


def equal(p: Row,b=2):
    v=projection(p,b)
    if v is not None and v==projection(fill(p,b),b):
        return v


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not n or (v:=equal(p,b)) is None:
        return
    if v<E:
        return times_power(n,v)
    if not x and n<E:
        x=ONE
    if x:
        return times(n,red(p,b,x))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if a:=red(p):
        print('X',fmt(a))
        r=solve(p)
        print('N',fmt(r) if r else 'UNKNOWN')
    else:
        print('OUTSIDE')
