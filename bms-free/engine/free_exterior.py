"""Read a suffix by the exterior operations of its low colours.

A test on inherited rows ensures that no interior control is hidden by
an exterior edge. The suffix itself is a strictly shorter arbitrary table.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from free_bms import Row,Column,control,parse,fmt,validate
from free_epsilon import iterate
from arithmetic import times,times_power,plus,log_head,head


class End(NamedTuple):
    body: Row
    # one possible set of operation types per low-zero column, empty for others
    kinds: tuple[frozenset[str],...]


def op(c: Column):
    if max(c)>1 or sum(c[1:])>1:
        return
    return ('OL','HG')[sum(c[1:])][c[0]]


def types_two(p: Row,b: int):
    end={0:0,1:1}
    kinds=[]
    for i,(f,g) in enumerate(p[b-1:],b):
        end[i]=end[g]
        if f>=b:
            if end[i]:
                return
            kinds.append(frozenset())
        else:
            kinds.append(frozenset((op((f,end[i])),)))
    return tuple(kinds)


def types(p: Row,b: int,letter_of=op):
    """Overapproximate the possible vectors on each label and low origin."""
    n=len(p)
    groups={i:{(p[i-1],i if p[i-1][0]<b else 0)} for i in range(b,n+1)}
    changed=True
    out=[set() for i in range(b,n+1)]
    while changed:
        changed=False
        for i in groups:
            for c,k in tuple(groups[i]):
                m=control(c)
                if not m or c[m-1]<b:
                    letter=letter_of(c)
                    if not letter:
                        return
                    assert k
                    out[k-b].add(letter)
                    continue
                t=c[m-1]
                for z,j in tuple(groups[t]):
                    v=c[:m-1]+z[m-1:],k if m>1 else j
                    if v not in groups[t]:
                        groups[t].add(v)
                        changed=True
    return tuple(map(frozenset,out))


@lru_cache(6000)
def cut(p: Row,b: int=2):
    if not 2<=b<=len(p) or len(p[0])<2:
        return
    a=p[b-1:]
    if any(1<v<b for c in a for v in c):
        return
    tags=(types_two if len(p[0])==2 else types)(p,b)
    if not tags:
        return
    q=tuple(tuple(x-b+1 if x>=b else 0 for x in c) for c in a)
    assert all(bool(u)==(not c[0]) for u,c in zip(tags,q))
    return End(q,tags)


def saturated(z: End,letters: str,n: Row,read,red):
    """Every letter among these op types counts as an occurrence."""
    good=[i for i,k in enumerate(z.kinds,1) if k and k.issubset(letters)]
    if not good:
        return False
    if all(k.issubset(letters) for k in z.kinds):
        return True
    u=z.body
    if good[0]==1 and red(u,n)==n:
        return True
    if head(n)!=n:
        return False
    if (j:=good[0])==1:
        return False
    if red(u,n)==n and (a:=read(u[:j])):
        if times(a,n)==n or (q:=red(u[:j],a)) and times(q,n)==n:
            return True
    if all(not k or i==1 or k.issubset(letters)
           for i,k in enumerate(z.kinds,1)) and (r:=read(u[:j-1])):
        return times(plus(r,n[:1]),n)==n
    return False


def value(p: Row,b: int,read,red):
    if not (z:=cut(p,b)):
        return
    kinds=frozenset().union(*z.kinds)
    a=p[:b-1]
    if not (n:=read(a)) or not (m:=read(z.body)):
        return
    if 'G' in kinds:
        if not saturated(z,'G',m,read,red):
            return
        x=red(a,n)
        if not x:
            if n>=((0,)*len(p[0]),(1,1)+(0,)*(len(p[0])-2)):
                return
            x=n[:1]
        y=iterate(x,m)
        return times(n,y),y
    if not (kinds & {'L','H'}):
        return plus(n,m),red(a,n)
    if saturated(z,'LH',m,read,red):
        x=red(a,n)
        if 'L' in kinds:
            x=times_power(x,m) if x and saturated(z,'L',m,read,red) else None
        return times_power(n,m),x
    if n<m and log_head(m)==m:
        return m,None


def routes(p: Row,read,red):
    if not p or len(p[0])<2:
        return
    for b in range(2,len(p)):
        if not any(1 in c[1:] for c in p[b-1:]):
            break
        if z:=value(p,b,read,red):
            yield z,b


if __name__=='__main__':
    from sys import argv
    from free_solver import normalize,simple_red
    p=parse(' '.join(argv[1:]))
    validate(p)
    def read(q):
        if r:=normalize(q):
            return r.answer
    for (n,x),b in routes(p,read,simple_red):
        print(b,fmt(n),fmt(x) if x else '?')
