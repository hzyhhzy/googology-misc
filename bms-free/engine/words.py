"""Finite expressions for labelled well-ordered words up to mutual embedding."""
from __future__ import annotations
from dataclasses import dataclass
from functools import lru_cache
from parents import Row, diagonal
from arithmetic import plus, times_power, ordinal_sum, next_epsilon, units, log_head


@dataclass(frozen=True, eq=False, slots=True)
class Word:
    kind: str
    counts: dict[int,Row]
    left: Word | None = None
    right: Word | None = None
    power: Row = ()


EMPTY = Word('empty', {})


def letter(colour: int, height: int) -> Word:
    return Word('letter', {colour:diagonal(height,1)})


def join(a: Word, b: Word) -> Word:
    if a is EMPTY:
        return b
    if b is EMPTY:
        return a
    data=dict(a.counts)
    for z,r in b.counts.items():
        data[z]=plus(data.get(z,()),r)
    return Word('join',data,a,b)


def chain_words(words) -> Word:
    value = EMPTY
    for item in words:
        value=join(value,item)
    return value


def repeat(w: Word, d: Row) -> Word:
    """Concatenate omega^d copies of w."""
    if not d or w is EMPTY:
        return w
    if w.kind=='power':
        d=plus(w.power,d)
        w=w.left
    return Word('power',{z:times_power(y,d) for z,y in w.counts.items()},w,None,d)


def copies(w: Word, n: Row) -> Word:
    """Concatenate exactly |n| copies of w."""
    return chain_words(repeat(w,log_head(p)) for p in units(n))


def eliminate(w: Word, target: int) -> Word:
    """Replace every occurrence of target by a repetition of the whole prefix."""
    if target not in w.counts:
        return w
    t=w.counts[target]
    one=diagonal(len(t[0]),1)
    pending=[w]
    a=EMPTY
    while pending:
        item=pending.pop()
        if isinstance(item,tuple):
            a=repeat(a,item)
        elif target not in item.counts:
            a=join(a,item)
        elif item.kind=='letter':
            a=repeat(a,one)
        elif item.kind=='join':
            pending.extend((item.right,item.left))
        else:
            assert item.kind=='power'
            pending.extend((item.counts[target],item.left))
    return a


def rename(w: Word, labels: dict[int,int]) -> Word:
    @lru_cache(None)
    def visit(x):
        if x is EMPTY:
            return x
        if x.kind=='letter':
            z,a=next(iter(x.counts.items()))
            return letter(labels.get(z,z),len(a[0]))
        if x.kind=='join':
            return join(visit(x.left),visit(x.right))
        return repeat(visit(x.left),x.power)
    return visit(w)


def length(w: Word) -> Row:
    if not w.counts:
        return ()
    if len(w.counts)==1:
        return next(iter(w.counts.values()))
    @lru_cache(None)
    def visit(x):
        if x is EMPTY:
            return ()
        if x.kind=='letter':
            return next(iter(x.counts.values()))
        if x.kind=='join':
            return plus(visit(x.left),visit(x.right))
        return times_power(visit(x.left),x.power)
    return visit(w)


def close_first(w: Word, first: int) -> Word:
    """Append (1,1,0,...) when only the first physical root has label 'first'."""
    return repeat(w,next_epsilon(w.counts[first]))
