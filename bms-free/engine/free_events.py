"""A low replay word with a test for growth of a previous colour.

L_i replays from i. A test C_i emits Z precisely if an M has appeared
since i. Other tests and Z do not themselves count as M. See free-events.
"""
from __future__ import annotations
from functools import lru_cache
from free_words import Word,atom,EMPTY,join,ideal,substitute,advance,selected
from free_open_nested import copies,count
from free_fan_length import ONE,omega

M,Z='m','z'
MARK,TICK=atom(M),atom(Z)
W=omega(ONE)


def query(t):
    return (t,)


def prepare(v: Word,t: int):
    """Resolve tests for t before resolving its low instructions."""
    token=query(t)
    if token not in v.letters:
        return v

    def observe(low,letters):
        if M in letters:
            return -1
        return min([low]+[e for e in letters if type(e) is int and e<t])

    def answer(low):
        return TICK if low<0 else EMPTY if low==t else atom(query(low))

    out=EMPTY
    low=t
    todo=[v]
    while todo:
        u=todo.pop()
        if token in u.letters and u.kind=='join':
            todo.extend(reversed(u.data))
            continue
        low=observe(low,u.letters)
        if token in u.letters:
            a=answer(low)
            u=substitute(u,lambda e:a if e==token else atom(e))
        out=join(out,u)
    return out


def lower(v: Word,t: int):
    v=prepare(v,t)
    if t not in v.letters:
        return v
    return advance(v,EMPTY,EMPTY,lambda e:int(e==t),2)[0]


def close(cells):
    """The closed low word, resolving the rightmost target first."""
    v=EMPTY
    for t,u in reversed(cells):
        v=lower(join(u,v),t)
    return v


def reduce_support(v: Word):
    """Keep only the support of a homogeneous limit block."""
    u=EMPTY
    for k in sorted(v.letters,key=str):
        u=join(u,atom(k))
    return ideal(((u,W),)) if u.letters else EMPTY


def has_tick(cells):
    """Only the finite support is needed for testing Z at a closed end."""
    v=EMPTY
    for t,w in reversed(cells):
        v=prepare(join(w,v),t)
        if Z in v.letters:
            return True
        if t in v.letters:
            # Resolving a low command repeats everything to its left.
            # A single limit retains every symbol from that prefix.
            v=advance(v,EMPTY,EMPTY,lambda e:int(e==t),2)[0]
            v=coarse(v)
    return False


def coarse(v: Word):
    if v.kind=='ideal':
        return reduce_support(v)
    if v.kind=='join':
        return join(coarse(v.data[0]),coarse(v.data[1]))
    return v


def power(t,w):
    return copies(atom(t),w)


def data(v):
    assert v.letters<={M,Z}
    return count(v,M),count(v,Z)


def test_frame(p,body,conditional=True):
    """Feed one packet whose first letter sends to p, then test activation."""
    return join(body,atom(query(p)) if conditional else TICK)
