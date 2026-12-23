"""Change the base epsilon and lift local fan evaluations by one level.

See free-open-balanced.zh-CN.md. The simple evaluator at the end is
independent of the nested interval interpreter in free_open_balanced.
"""
from __future__ import annotations
from functools import lru_cache
from free_open import sector,E,EPS,finish
from free_flat import boundary,syntax
from free_fan import o,KAPPA
from free_fan_length import State,play
from arithmetic import log_head
from free_bms import Row,fmt,parse


def formal(c,d=E):
    t,y,x=boundary(c,d)
    w,blocks=syntax(c,t,d,False,tags=False)
    z=play(w,blocks,State(y,y,log_head(y)))
    assert z.x==x
    return z


def difference(a,b):
    """The ordinal delta such that a + delta = b."""
    assert o.cmp(a,b)<=0
    i=0
    while i<len(a) and a[i] is b[i]:
        i+=1
    return b[i:]


@lru_cache(8192)
def lift(a,base=EPS):
    out=[]
    for t in a:
        if t.kind==o.POWER:
            out.extend(o.omega(lift(t.body,base)))
        elif not t.kind:
            if o.cmp((t,),base)<0:
                out.append(t)
            else:
                body=difference(base[0].body,t.body)
                out.append(o._term(1,lift(body,base)))
        else:
            out.append(o._term(t.kind+1,lift(t.body,base)))
    return tuple(out)


@lru_cache(8192)
def specialize(a,base=EPS):
    """Substitute a coded epsilon for O1 and lower the higher levels."""
    out=[]
    for t in a:
        if not t.level:
            assert o.cmp((t,),base)<0
            out.append(t)
        elif t.kind==o.POWER:
            out.extend(o.omega(specialize(t.body,base)))
        elif t.kind==1:
            body=specialize(t.body,base)
            out.append(o._term(0,o.add(base[0].body,body)))
        else:
            out.append(o._term(t.kind-1,specialize(t.body,base)))
    return tuple(out)


def forecast(p: Row,b=2,x=None):
    c=sector(p,b)
    if c:
        return finish(lift(o.read_standard(formal(c).n)),
                      o.read_standard(x) if x else o.ONE)
