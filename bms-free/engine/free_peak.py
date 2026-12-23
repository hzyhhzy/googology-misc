"""Normalize a single double edge above a unary prefix.

A higher row may cut anywhere. Its lower row can be external to the
cut, skip the cut or hit it. The copied seam must itself be unary.
"""
from __future__ import annotations
from typing import NamedTuple
from free_bms import Row, Column, control, parse, validate, matrix_text
from free_unary import unary, normalize as unary_nf, ROOT
from free_words import atom, advance, scan, length, Word, EMPTY, ideal, join, substitute

OMEGA = ((0,), (1,))


class Peak(NamedTuple):
    cut: int
    address: int
    row: int


def peak(p: Row) -> Peak | None:
    if not p or not unary(p[:-1]):
        return
    last = p[-1]
    m = control(last)
    if not m:
        return
    u = last[m-1]
    # This test is exactly what makes every nonzero term unary.
    if control(p[u-1]) >= m:
        return
    support = [(a,s) for s,a in enumerate(last[:m-1],1) if a]
    if len(support) == 1:
        return Peak(u,*support[0])


def token(c: Column):
    return next(((a,r) for r,a in enumerate(c,1) if a), ROOT)


def block(p: Row, start: int, head: tuple[int,int], incoming: Word):
    """Append an open tail to p[start..]. Return old X, final X and increment."""
    x,y = EMPTY,EMPTY
    for i in range(len(p),start-1,-1):
        letter = head if i==start else token(p[i-1])
        def action(t):
            return 0 if t[0]!=i else (1 if t[1]<=letter[1] else -1)
        x,z = scan(x,atom(letter),atom(ROOT),action)
        y,_,incoming = advance(incoming,x,z,action)
    return x,y,incoming


def connect(w: Word, a: int) -> Word:
    return substitute(w,lambda t: atom((a,t[1]) if t[0]==-1 else t))


def copies(p: Row, cut: int, a: int, r: int) -> Word | None:
    """Open word after the original block, or None if cofinal at epsilon_0."""
    head = (a,r) if a<cut else (-1,r)
    y1,_,_ = block(p,cut,head,EMPTY)
    if a<cut:
        return ideal([(y1,OMEGA)])
    _,_,delta = block(p,cut,head,connect(y1,a))
    if head in delta.letters:
        return None
    return join(y1,ideal([(delta,OMEGA)]))


def normalize(p: Row) -> Row:
    h = validate(p)
    if unary(p):
        return unary_nf(p)
    z = peak(p)
    if z is None:
        raise ValueError('expected a unary prefix and a unary copied seam')
    tail = copies(p[:-1],*z)
    if tail is None:
        return ((0,)*h, (1,1)+(0,)*(h-2))
    _,out,_ = block(p[:-1],1,ROOT,connect(tail,z.address))
    assert out.letters == frozenset((ROOT,))
    return tuple((x,)+(0,)*(h-1) for (x,) in length(out))


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    a=cli.parse_args()
    try:
        print(matrix_text(normalize(parse(' '.join(a.columns)))))
    except ValueError as err:
        cli.error(str(err))
