"""A later high reference allows a whole copy before the later context.

Uses absolute 1-based addresses. This rule uses the local piece of the last
segment only. No maximization of global representatives is performed here.
For the argument see marked-follow.zh-CN.md.
"""
from __future__ import annotations

from typing import NamedTuple
from parents import Row, chain, control, expand, relative, standard, validate, matrix_text, parse
from marked_block import sealed
from marked_high import Skip, skip
from marked_linked import Part, constant, stored, final_piece
from marked_return import first_child
from ordinary_general import locate


def append_copies(p:Row,u:int,r:int,count:int=1):
    """The original, followed by copies with r low edges to the previous head."""
    assert 1<=u<=len(p) and 1<=r<len(p[0]) and count>=0
    return expand(p+(constant(u,r+1,len(p[0])),),count)


def insert(p:Row,u:int,end:int,r:int,count:int=1):
    """Insert before a sealed suffix with an incoming edge to u in row r+1."""
    if not sealed(p,u,end) or r>=len(p[0]) or not any(c[r]==u for c in p[end:]):return
    q=append_copies(p[:end],u,r,count)
    return q+relative(p[end:],end+1,len(q)+1)


class Follow(NamedTuple):
    info:Skip
    v:int
    last:Part
    front:Row
    result:Row

    @property
    def kind(self):
        return 'forest' if self.last.power else 'right'

    def verify(self,p:Row,k:int=1):
        from marked_follow_check import check
        return check(p,self,k)


def last_return(p:Row,a:Skip,*,check=None):
    """Parametrize a comparison between the prefix and its last-piece rewrite."""
    x,b,r,u=a[:4]
    v=first_child(p,b,u)
    part=final_piece(p[:x],b,x,check=check)
    q=p[:b-1]+(a.high,)+relative(part.result[x-1:],x,b+1)
    out=q+relative(p[x:],x+1,len(q)+1)
    assert p<out and len(out)<=len(p)+int(part.protected)
    return Follow(a,v,part,q,out)


def route(p:Row,a:Skip):
    """Name a sufficient condition. An empty name does not decide equality."""
    x,b,r,u=a[:4]
    if r>=len(p[0]) or a.level(p)=='high' or p[x-1][0]==b:return ''
    if not sealed(p,b,x,r) or not standard(stored(p[:x],b)):return ''
    if sealed(p,u,x):
        return 'sealed' if any(u in c[r:] for c in p[x:]) else ''
    v=first_child(p,b,u)
    if p[v-1][r]==u:return 'deep'
    if any(u in c[r:] for c in p[u:b]):return ''
    if any(u in c[r:] for c in p[x:-1]):return ''
    s=control(p[-1])
    return 'group' if s>r and p[-1][s-1]==u else ''


def applies(p:Row,a:Skip):
    return bool(route(p,a))


def replace(p:Row,x:int|None=None,*,check:int|None=None):
    validate(p)
    if x is None:
        hit=locate(p)
        if hit is None:return
        x=hit[0]
    if x<2 or x>=len(p) or not standard(p[:x-1]):return
    a=skip(p,x)
    if not a or not applies(p,a):return
    op=last_return(p,a,check=check)
    if check is not None:assert op.verify(p,check)
    return op


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    opt=cli.parse_args()
    try:
        p=parse(' '.join(opt.columns))
        result=replace(p,check=opt.check)
    except ValueError as err:
        cli.error(str(err))
    if not result:
        print('not applicable')
        raise SystemExit(1)
    print('x b r u',*result.info[:4],result.kind)
    print(matrix_text(result.result))
