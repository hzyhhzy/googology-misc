"""The first epsilon strictly above Lambda_h. See epsilon.zh-CN.md.

The decision algorithm is unconditional in every height. The constructive
algorithm below the cut only requires the (h-1)-row root-colour problem.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from parents import Row, expand, validate, parse, fmt, standard, diagonal
from partial import components, sub
from words import EMPTY, Word, length, letter, join, chain_words, repeat, rename, eliminate
from arithmetic import next_epsilon
from bands import substitute
from segments import colour_two


def boundary(h: int) -> Row:
    if h<2:
        raise ValueError('need at least two rows')
    return next_epsilon(diagonal(h,2))


def islands(a: Row):
    """1-based closed intervals avoiding root 1 and containing a peak."""
    last=[0]*(len(a)+1)
    upper=last.copy()
    for i,c in enumerate(a,1):
        for r,v in enumerate(c):
            if v:
                last[v]=i
                if r:
                    upper[v]=i
    for i,c in enumerate(a,1):
        if i==1 or c[0]:
            continue
        seen=False
        end=upper[i]
        for j in range(i+1,len(a)+1):
            d=a[j-1]
            if 0<d[0]<i:
                break
            seen=seen or bool(d[-1])
            end=max(end,last[j])
            if seen and end<=j:
                yield i,j


def exposed(a: Row):
    """Peaks contributing at least Lambda_h occurrences of root 1."""
    cover=[0]*(len(a)+2)
    for i,j in islands(a):
        cover[i]+=1
        cover[j+1]-=1
    k=0
    for i,c in enumerate(a,1):
        k+=cover[i]
        if c[-1] and not k:
            yield i


def root_large(a: Row) -> bool:
    return next(exposed(a),None) is not None


def without(a: Row,i: int,j: int):
    return a[:i]+tuple(tuple(v-(j-i) if v>j else v for v in c)
                       for c in a[j:])


class Rule(NamedTuple):
    name: str
    offset: int=0
    left: Row=()
    right: Row=()


def split(a: Row) -> Rule:
    if not a:
        return Rule('empty')
    if not any(c[-1] for c in a):
        return Rule('lower')
    parts=components(a)
    if len(parts)>2:
        b=parts[-2]
        return Rule('sum',b,a[:b],sub(a,b,len(a)))
    if not any(c[-1] for c in a[:-1]):
        return Rule('peak')
    z=next(islands(a),None)
    if z:
        i,j=z
        return Rule('island',i,sub(a,i-1,j),without(a,i,j))
    b=components(sub(a,1,len(a)))[-2]+1
    if not any(1 in c[1:] for c in a[b:]):
        return Rule('low',b,a[:b],sub(a,b,len(a)))
    return Rule('obstruction')


def large(a: Row) -> bool:
    """Is the rank at least the boundary? Expects a valid table of height >=2."""
    stack=[a]
    while stack:
        r=split(stack.pop())
        if r.name=='obstruction':
            return True
        if r.left:
            stack.extend((r.left,r.right))
    return False


def compare(a: Row) -> int:
    if not a:
        return -1
    if validate(a)<2:
        raise ValueError('need at least two rows')
    if not large(a):
        return -1
    return int(large(expand(a,2)))


class Witness(NamedTuple):
    first: int
    last: int
    peak: int
    high: int


def witness(a: Row):
    """Independent existential test, convenient when the four positions matter."""
    for i in range(3,len(a)+1):
        for t in range(1,i-1):
            if not any(c[-1]>=t for c in a[t:i-1]):
                continue
            b=components(sub(a,t,i))[-2]+t+1
            w=next((j for j in range(b,i+1) if t in a[j-1][1:]),None)
            if w is None:
                continue
            e=next((q+t-1 for q in exposed(sub(a,t-1,i)) if q+t-1<i),None)
            if e:
                return Witness(t,i,e,w)
    return None

def colours(a: Row,lower=None):
    """Physical colours are negatives of original root addresses."""
    if not a:
        return EMPTY
    h=validate(a)
    if h==1:
        return colour_two(a)

    @lru_cache(None)
    def visit(x):
        name,b,u,v=split(x)
        if name=='obstruction':
            return None
        if name=='peak':
            z=chain_words(letter(-i,h) for i,c in enumerate(x,1) if not c[0])
            return repeat(z,diagonal(h,2))
        if name=='lower':
            y=tuple(c[:-1] for c in x)
            w=(lower(y) if lower else
               colour_two(y) if h<=3 else colours(y))
            if w is None:
                return None
            return substitute(w,{i:letter(i,h) for i in w.counts},h)
        left=visit(u)
        if left is None:
            return None
        right=visit(v)
        if right is None:
            return None
        if name=='island':
            body=rename(left,{j:j-b+1 for j in left.counts})
            data={i:body if i==-b else letter(i if i>-b else i-len(u)+1,h)
                  for i in right.counts}
            return substitute(right,data,h)
        if name=='sum':
            return join(left,rename(right,{i:i-b for i in right.counts}))
        assert name=='low'
        remap={i:(1 if x[b-i-1][0] else i-b) for i in right.counts}
        return eliminate(join(left,rename(right,remap)),1)

    return visit(a)


def normalize(a: Row,lower=None):
    if not a:
        return ()
    h=validate(a)
    if h<2:
        return length(colour_two(a))
    result=compare(a)
    if result>0:
        return None
    if result==0:
        return boundary(h)
    w=colours(a,lower)
    if w is None:
        return None
    z=length(w)
    assert standard(z) and z<boundary(h)
    return z


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns',nargs='+')
    p.add_argument('--witness',action='store_true')
    args=p.parse_args()
    a=parse(' '.join(args.columns))
    v=compare(a)
    print('rank',{-1:'<',0:'=',1:'>'}[v],'|'+fmt(boundary(len(a[0])))+'|')
    if args.witness:
        print('exposed',list(exposed(a)))
        print('witness',witness(a))
        if v>0:
            print('witness in [2]',witness(expand(a,2)))
    b=normalize(a)
    print('UNKNOWN' if b is None else fmt(b))
