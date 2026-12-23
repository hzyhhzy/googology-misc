"""Read relative words through a cut whose first cell can be a low bridge.

Ordinary scan steps still allow arbitrary prefix replacements. When a
controller points at this cut twice, use a distinguished letter, and
continuous iteration of the next-epsilon operation at arbitrary height.
"""
from __future__ import annotations
from functools import lru_cache
from arithmetic import exp_omega, next_epsilon
from free_bms import Row, Column, validate, fmt, parse, control
from free_epsilon import mixed
from free_scan import Obstruction, step, bad
from free_star import Pair
from free_words import Word, EMPTY, atom, join, selected, ideal, substitute, length
from parents import diagonal

RED=None


def repeat(w: Word,cap: Row) -> Word:
    return ideal(((w,cap),))


def replace(w: Word,c) -> Word:
    return substitute(w,lambda a:atom(c if a is RED else a))


def commands(t: int,z: Column,w: Word):
    """A positive low action, a reset to an exterior column, or a double hit."""
    labels={}
    bound=len(z)+1
    high=control(z)
    for c in w.letters:
        if max(c)>t:
            return Obstruction(t,c)
        if t not in c:
            labels[c]=('O',None)
            continue
        m=control(c)
        if c[m-1]!=t:
            return Obstruction(t,c)
        if m==1:
            labels[c]=('L',None)
            continue
        bound=min(bound,m)
        if c[0]==t and not any(c[1:m-1]):
            labels[c]=('G',None)
        elif t not in c[:m-1]:
            b=c[:m-1]+(0,)*(len(c)-m+1)
            high=max(high,control(b))
            labels[c]=('H',b)
        else:
            return Obstruction(t,c)
    if high>=bound:
        return Obstruction(t,next(c for c in labels if control(c)==bound and t in c))
    return labels


def play(w: Word, labels, h: int, y=None) -> Word:
    """Consume full column symbols. RED stands for the initial column."""
    if y is None:
        y=atom(RED)
    omega=exp_omega(diagonal(h,1))

    @lru_cache(None)
    def red(v):
        return selected(v,lambda a:a is RED,h)

    def plain(v):
        return substitute(v,lambda t:atom(t) if labels[t][0]=='O' else EMPTY)

    def count(v,kinds):
        return selected(v,lambda a:labels[a][0] in kinds,h)

    todo=[w]
    while todo:
        v=todo.pop()
        if v is EMPTY:
            continue
        kinds={labels[t][0] for t in v.letters}
        if kinds=={'O'}:
            y=join(y,v)
        elif v.kind=='join':
            todo.extend(reversed(v.data))
        elif v.kind=='atom':
            tag,b=labels[v.data[0]]
            if tag=='L':
                y=repeat(y,omega)
            elif tag=='H':
                y=join(y,repeat(replace(y,b),omega))
            else:
                assert tag=='G'
                y=repeat(y,next_epsilon(red(y),h))
        else:
            assert v.kind=='ideal'
            d=count(v,'L')
            a=count(v,'LH')
            resets={labels[t][1] for t in v.letters if labels[t][0]=='H'}
            if 'G' in kinds:
                r=mixed(red(y),d,count(v,'G'))
            else:
                r=exp_omega(d) if d else ()
            cap=max(r,exp_omega(a,h))
            terms=[(plain(u),max(k,cap)) for u,k in v.data]
            terms.extend((replace(y,b),cap) for b in resets)
            if r:
                y=ideal(terms+[(y,r)])
            else:
                y=join(y,ideal(terms))
    return y


def boundary(t: int,z: Column,w: Word, *, keep=False) -> Word | Obstruction:
    h=len(z)
    if not keep and not bad(t,w):
        return step(t,(z,),w,h=h)[z]
    labels=commands(t,z,w)
    if isinstance(labels,Obstruction):
        return labels
    y=play(w,labels,h)
    return y if keep else replace(y,z)


def relative(p: Row,start=1, *, tail: Word=EMPTY,keep=False):
    validate(p)
    if not 1<=start<=len(p)+1:
        raise ValueError("cut out of range")
    w=tail
    for t in range(len(p),start-1,-1):
        w=boundary(t,p[t-1],w,keep=keep and t==start)
        if isinstance(w,Obstruction):
            return w
    return w


def solve(p: Row) -> Pair | None:
    if not p:
        return Pair((),())
    w=relative(p,keep=True)
    if isinstance(w,Obstruction):
        return
    h=len(p[0])
    n=length(w,h)
    x=selected(w,lambda t:t is RED,h)
    return Pair(n,x)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    v=solve(p)
    print(relative(p,keep=True) if v is None else (fmt(v.rank),fmt(v.red)))
