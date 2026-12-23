"""Two-row changes with arbitrary continuation. See free-silent.zh-CN.md."""
from __future__ import annotations
from free_bms import Row, fmt, parse
from free_activity import last


def reversible(p: Row):
    """A short high detour followed by a double cut. Only B has outside users."""
    if not p or len(p[0])!=2:
        return
    for b,(_,g) in enumerate(p[:-2],1):
        f,u=p[b]
        if g>1 or u!=b or f>=b or (g and f>1) or p[b+1]!=(b+1,b+1):
            continue
        if not any(x in (b+1,b+2) for col in p[b+2:] for x in col):
            yield b


def skip(p: Row,b: int) -> Row:
    return p[:b]+((p[b][0],p[b-1][1]),)+p[b+1:]


def overrides(p: Row):
    """Completing a single 01 followed by a stronger jump."""
    if not p or len(p[0])!=2:
        return
    for b,c in enumerate(p[:-2],1):
        if c==(0,1) and p[b] in ((1,1),(1,b)) and p[b+1]==(b+1,b+1):
            yield b


def enable(p: Row,b: int) -> Row:
    return p[:b-1]+((1,1),)+p[b:]


def reduce(p: Row) -> Row:
    while True:
        if b:=next(overrides(p),None):
            p=enable(p,b)
        elif b:=next(reversible(p),None):
            p=skip(p,b)
        else:
            return p


def silent(p: Row):
    """Isolated in-edges into a block are prohibited. Results preserve X only."""
    if not p or len(p[0])!=2:
        return
    dest={}
    for i,c in enumerate(p,1):
        for x in c:
            dest[x]=i
    for v,(_,g) in enumerate(p[:-1],1):
        end=0
        for i in range(v+1,len(p)+1):
            a,t=p[i-1]
            if 0<a<=v or (1<t<=v and (t!=v or g>1)):
                break
            end=max(end,dest.get(i,0))
            if end<=i:
                yield v,i


def erase(p: Row,v: int,i: int) -> Row:
    return p[:v]+tuple(tuple(a if a<=v else a-(i-v) for a in c) for c in p[i:])


def prune(p: Row) -> Row:
    if p and len(p[0])==2:
        while True:
            p=p[:last(p)]
            z=next(silent(p),None)
            if not z:
                break
            p=erase(p,*z)
    return p


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    print('rank:',fmt(reduce(p)))
    print('red only:',fmt(prune(p)))
