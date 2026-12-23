"""Finite descriptions of interleaved transfinite words, up to mutual embedding.

I((U_i,K_i)) denotes a cofinal word for concatenations with <K_i copies
of U_i, in arbitrary order. All K_i are multiplicatively indecomposable
and infinite. Counts and bounds are standard parent-address tables.
"""
from __future__ import annotations
from collections.abc import Callable, Hashable, Iterable
from dataclasses import dataclass
from functools import lru_cache

from arithmetic import plus, exp_omega, times_power
from parents import Row, diagonal


@dataclass(frozen=True, eq=False, slots=True)
class Word:
    kind: str
    data: tuple
    letters: frozenset


EMPTY = Word('empty', (), frozenset())


def atom(x: Hashable) -> Word:
    return Word('atom', (x,), frozenset((x,)))


def join(x: Word, y: Word) -> Word:
    if x is EMPTY:
        return y
    if y is EMPTY:
        return x
    return Word('join', (x,y), x.letters | y.letters)


def ideal(pairs: Iterable[tuple[Word,Row]]) -> Word:
    """Empty generators do not matter. Equal generators share the larger cap."""
    d = {}
    for x, cap in pairs:
        if x is EMPTY:
            continue
        if not cap:
            raise ValueError('a nonempty generator requires a positive bound')
        d[x] = max(d.get(x, ()), cap)
    if not d:
        return EMPTY
    return Word('ideal', tuple(d.items()), frozenset().union(*(x.letters for x in d)))


def selected(w: Word, predicate: Callable[[Hashable], bool], h: int) -> Row:
    """Order type of positions carrying a selected letter, not a commutative sum."""
    @lru_cache(None)
    def visit(x: Word) -> Row:
        if x is EMPTY:
            return ()
        if x.kind == 'atom':
            return diagonal(h,1) if predicate(x.data[0]) else ()
        if x.kind == 'join':
            return plus(visit(x.data[0]),visit(x.data[1]))
        # cap is a single principal term. Each nonzero product is also
        # principal. A finite interleaving has this maximum as supremum.
        return max(times_power(visit(v), _exponent(cap)) for v,cap in x.data)
    return visit(w)


def _exponent(cap: Row) -> Row:
    from arithmetic import log_head
    return log_head(cap)


def length(w: Word, h: int = 1) -> Row:
    return selected(w, lambda _: True, h)


def substitute(w: Word, replacement: Callable[[Hashable], Word]) -> Word:
    """Replace symbols by words, preserving joins and limit bounds."""
    @lru_cache(None)
    def visit(x: Word) -> Word:
        if x is EMPTY:
            return x
        if x.kind == 'atom':
            return replacement(x.data[0])
        if x.kind == 'join':
            return join(visit(x.data[0]),visit(x.data[1]))
        return ideal((visit(v), cap) for v,cap in x.data)
    return visit(w)


def advance(w: Word, x: Word, z: Word, action: Callable[[Hashable], int],
            h: int = 1) -> tuple[Word,Word,Word]:
    """Consume a word with two registers.

    A plain letter appends to both. A positive action replaces X by X^omega,
    a negative action replaces X by X Z^omega. Either replaces Z by Z^omega.
    Return the two final registers and just the new part of X.
    """
    @lru_cache(None)
    def leftover(v: Word) -> Word:
        if v is EMPTY or not any(action(t) for t in v.letters):
            return v
        if v.kind == 'atom':
            return EMPTY
        if v.kind == 'join':
            return join(leftover(v.data[0]),leftover(v.data[1]))
        return ideal((leftover(a),b) for a,b in v.data)

    omega = exp_omega(diagonal(h,1))
    todo = [w]
    added = EMPTY
    while todo:
        v = todo.pop()
        if v is EMPTY:
            continue
        signs = {action(t) for t in v.letters}
        if not (signs - {0}):
            x,z = join(x,v),join(z,v)
            added = join(added,v)
        elif v.kind == 'join':
            todo.extend(reversed(v.data))
        elif v.kind == 'atom':
            z = ideal([(z,omega)])
            if action(v.data[0]) > 0:
                x = ideal([(x,omega)])
                added = join(added,x)
            else:
                x = join(x,z)
                added = join(added,z)
        else:
            assert v.kind == 'ideal'
            good = selected(v, lambda t: action(t)>0, h)
            total = selected(v, lambda t: action(t)!=0, h)
            assert total
            bound = exp_omega(total)
            both = [(leftover(u), max(k,bound)) for u,k in v.data]
            new_z = ideal(both + [(z,bound)])
            if any(s<0 for s in signs):
                both.append((z,bound))
            if good:
                x = ideal(both + [(x,exp_omega(good))])
                added = join(added,x)
            else:
                part = ideal(both)
                x = join(x,part)
                added = join(added,part)
            z = new_z
    return x,z,added


def scan(w: Word, x: Word, z: Word, action: Callable[[Hashable], int],
         h: int = 1) -> tuple[Word,Word]:
    a,b,_ = advance(w,x,z,action,h)
    return a,b
