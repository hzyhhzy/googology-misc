"""Reduce an arbitrary many-row word to single epsilon values and word operations."""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, parse, fmt, validate, control, diagonal, expand, covers
from partial import components, sub
from words import EMPTY, letter, chain_words, repeat, rename, join, eliminate, length
from bands import substitute
from arithmetic import next_epsilon
from epsilon import without


def connected_slots(a: Row):
    """All nontrivial closed connected replaceable intervals, right ends increasing."""
    last=[0]*(len(a)+1)
    upper=last.copy()
    for i,c in enumerate(a,1):
        for j,v in enumerate(c):
            if v:
                last[v]=i
                if j:
                    upper[v]=i
    stack=[]
    for i,c in enumerate(a,1):
        first,external=i,0
        while c[0] and c[0]<first:
            start,tail=stack.pop()
            external=max(external,last[first],tail)
            first=start
        stack.append((first,external))
        if 1<first<i and max(external,upper[first])<=i:
            yield first,i


def compact(a: Row):
    """K(a) and the original 1-based address of each remaining column."""
    if not a:
        return (),()
    n=components(a)[1]
    removed=[0]*(n+2)
    for i,j in connected_slots(a[:n]):
        removed[i+1]+=1
        removed[j+1]-=1
    address=[0]*(n+1)
    kept=[]
    total=0
    for i in range(1,n+1):
        total+=removed[i]
        if not total:
            kept.append(i)
            address[i]=len(kept)
    y=tuple(tuple(address[p] for p in a[i-1]) for i in kept)
    return y,tuple(kept)


def primitive(a: Row):
    return bool(a) and len(components(a))==2 and next(connected_slots(a),None) is None


def relative_start(a: Row,t: int):
    """Start of the last connected segment after t. Assumes 1 <= t < n."""
    return components(sub(a,t,len(a)))[-2]+t+1


def high_witness(a: Row,t: int=1,*,earlier=False):
    if t>=len(a):
        return 0
    b=relative_start(a,t)
    return next((w for w in range(b,len(a)+1-int(earlier))
                 if t in a[w-1][1:]),0)


def replayed(a: Row):
    """A high edge made visible again by the final first-row action, if any."""
    if not a or not a[-1][0]:
        return None
    # Only selected earlier addresses can be hit. At t the final relative
    # component starts at the previously selected (larger) address.
    high=[0]*len(a)
    low=high.copy()
    for i,c in enumerate(a[:-1],1):
        if c[0]:
            low[c[0]]=i
            for p in c[1:]:
                if p:
                    high[p]=i
    cut=a[-1][0]
    for t in range(cut-1,0,-1):
        if high[t]>=cut:
            return t,high[t]
        if low[t]>=cut:
            cut=t
    return None


def pure_step(a: Row):
    """A terminal (p,1) with no replayed high. Returns its low version."""
    if control(a[-1])==2 and a[-1][1]==1 and not replayed(a):
        return a[:-1]+((a[-1][0],)+(0,)*(len(a[0])-1),)
    return None


def shifted(a: Row,k: int):
    """Ordinary lower-cover certificate for the root-colour theorem."""
    n=len(a)
    assert primitive(a) and n>1
    m=control(a[-1])
    u=a[-1][m-1]
    assert u!=1 or m!=1
    x=expand(a,k)
    y,old=compact(expand(a,k+n+1))
    new={i:j for j,i in enumerate(old,1)}
    pos=tuple(range(1,u))+tuple(new[i+n*(n-u)] for i in range(u,len(x)+1))
    assert covers(x,y,pos)
    return x,y,pos


class Rule(NamedTuple):
    name: str
    start: int=0
    left: Row=()
    right: Row=()


def split(a: Row,*,steps=True):
    """Either a shorter pair, a low version, or a primitive epsilon value."""
    if not a:
        return Rule('empty')
    if len(a)==1:
        return Rule('root')
    cuts=components(a)
    if len(cuts)>2:
        b=cuts[-2]
        return Rule('sum',b,a[:b],sub(a,b,len(a)))
    z=next(connected_slots(a),None)
    if z:
        i,j=z
        return Rule('island',i,sub(a,i-1,j),without(a,i,j))
    b=relative_start(a,1)-1
    if not any(1 in c[1:] for c in a[b:]):
        return Rule('low',b,a[:b],sub(a,b,len(a)))
    if steps:
        z=pure_step(a)
        if z:
            return Rule('epsilon',0,z)
    return Rule('limit')

def palette(a: Row,v: Row):
    """For a primitive high-root input of rank |v|, a representative of its word."""
    colours=chain_words(letter(-i,len(a[0])) for i,c in enumerate(a,1) if not c[0])
    return repeat(colours,v)


def combine(a: Row,r: Rule,visit):
    if r.name=='empty':
        return EMPTY
    h=len(a[0])
    if r.name=='root':
        return letter(-1,h)
    left=visit(r.left)
    if left is None:
        return None
    if r.name=='epsilon':
        return palette(a,next_epsilon(length(left)))
    right=visit(r.right)
    if right is None:
        return None
    b=r.start
    if r.name=='island':
        body=rename(left,{j:j-b+1 for j in left.counts})
        data={i:body if i==-b else letter(i if i>-b else i-len(r.left)+1,h)
              for i in right.counts}
        return substitute(right,data,h)
    if r.name=='sum':
        return join(left,rename(right,{i:i-b for i in right.counts}))
    assert r.name=='low'
    remap={i:(1 if a[b-i-1][0] else i-b) for i in right.counts}
    return eliminate(join(left,rename(right,remap)),1)


def colours(a: Row,resolve,*,steps=True):
    """resolve is only asked for the scalar of primitive high-root tables."""
    validate(a)
    def visit(x):
        r=split(x,steps=steps)
        if r.name=='limit':
            y=resolve(x)
            return palette(x,y) if y else None
        return combine(x,r,visit)
    return visit(a)


def terminals(a: Row,*,steps=True):
    """Remaining scalar requests, including ones with immediate known answers."""
    todo=[a]
    while todo:
        x=todo.pop()
        r=split(x,steps=steps)
        if r.name=='limit':
            yield x
        if r.right:
            todo.append(r.right)
        if r.left:
            todo.append(r.left)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns',nargs='+')
    a=parse(' '.join(p.parse_args().columns))
    validate(a)
    print('first-root count = rank of',fmt(compact(a)[0]))
    print('type',split(a).name)
    for x in terminals(a):
        print('epsilon value required',fmt(x))
