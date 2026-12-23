"""Open high edges to column one as a formal regular weight.

For now evaluate one local fan with positive low cells and all local
high inputs contained in low-isolated intervals. A countable epsilon
acts as the algebraic placeholder, not as the final ordinal weight.
"""
from __future__ import annotations
from functools import lru_cache
from free_bms import Row,parse,fmt,validate
from free_fan import o,KAPPA
from free_fan_length import State,play,cover
from free_flat import syntax,boundary
from parents import diagonal,standard
from arithmetic import log_head

E=diagonal(2,2)
EPS=o.read_standard(E)


def sector(p: Row,b=2):
    """Translate to a local fan. High flag 2 is a fixed-weight ordinary packet."""
    if not 1<b<=len(p) or len(p[0])!=2 or p[b-1]!=(1,1):
        return
    if any(not f or 1<f<b or g not in (0,1,b) for f,g in p[b:]):
        return
    return ((0,2),)+tuple((f-b+1 if f!=1 else 0,1 if g==b else 2 if g else 0)
                           for f,g in p[b:])


def inactive(c):
    q=((0,0),)+tuple((f,int(g==1)) for f,g in c[1:])
    try:
        cover(q)
        return True
    except AssertionError:
        return False


def formal(c,d=E):
    """Count both low source colours as payload, preserving all local controls."""
    assert inactive(c)
    w,blocks=syntax(c,1,d,False,tags=False)
    return play(w,blocks,State(d,d,log_head(d)))


@lru_cache(8192)
def regularize(a):
    out=[]
    for t in a:
        if t.kind==o.POWER:
            out.extend(o.omega(regularize(t.body)))
        else:
            assert (t,)==EPS,t
            out.extend(KAPPA)
    return tuple(out)


def finish(m,x=o.ONE):
    q=tuple(t for t in m if t.level)
    tail=m[len(q):]
    base=x
    for t in q:
        base=o.collapse(base,(t,),1,o.ONE,verify=True)
    a=o.encode(o.mul(base,tail))
    assert standard(a)
    return a


def solve(p,b=2,x=None):
    c=sector(p,b)
    if not c or not inactive(c):
        return
    if x is None:
        if b!=2:
            return
        x=p[:1]
    d=formal(c)
    return finish(regularize(o.read_standard(d.n)),o.read_standard(x))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    z=solve(p)
    print(fmt(z) if z else 'OUTSIDE')
