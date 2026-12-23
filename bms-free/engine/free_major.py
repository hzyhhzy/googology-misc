"""A large active local head after an arbitrary first return to column 1.

See free-major.zh-CN.md. The test includes nested children and permits the
low slot of the head itself to be empty.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import times
from free_bms import Row,parse,fmt,validate
from free_fan import o
from free_forest import FIRST,truncate
from free_open import E
from free_open_nested import tree
from free_single import layer,result


def smaller(p,t,bound):
    for u in t.children:
        if o.cmp(layer(p,u).local,bound)>=0 or not smaller(p,u,bound):
            return False
    return True


@lru_cache(8192)
def key(p: Row,b=2):
    if not p or len(p[0])!=2 or not 1<b<len(p):
        return
    if not any(f==1 for f,g in p[b-1:-1]):
        return
    if not (t:=tree(p,b,coloured=True,plain=True)):
        return
    v=layer(p,t)
    w=v.local
    if o.cmp(w,FIRST)<0 or o.eps(w)!=w:
        return
    if w==layer(p,truncate(t)).local or not smaller(p,t,w):
        return
    assert v.exact==w
    return v


def red(p: Row,b=2,x=None):
    if b==2:
        x=p[:1]
    if x and (v:=key(p,b)):
        return o.encode(result(v,o.read_standard(x)))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=p[:1]
    if not n:
        return
    if not x and n<E:
        x=n[:1]
    if y:=red(p,b,x):
        return times(n,y)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=key(p):
        print('w',o.show(v.local))
        print('X',fmt(red(p)))
        print('N',fmt(solve(p)))
    else:
        print('OUTSIDE')
