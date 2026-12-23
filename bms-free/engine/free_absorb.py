"""Bound all local head counts strictly below a new epsilon of the outer head."""
from __future__ import annotations
from functools import lru_cache
from arithmetic import plus,times,log_head
from free_activity import last
from free_bms import Row,parse,fmt,validate
from free_fan import Sweep,o,KAPPA
from free_pair import red,flat,ONE
from free_flat import low_tail
from free_unary import normalize as unary_nf
from parents import standard


def safe(p,b,y):
    """Whether all terms of this last active step have an encoding below y.

    The second low scan may use y as a closed bound, even though every
    actual outer opening uses a principal weight strictly below y.
    """
    end=y[0].body[-1:]
    s=Sweep()
    for i,(f,g) in enumerate(p[b:],b+1):
        w=KAPPA if g==b else y if g else o.ONE
        u=s.enter(i-b+1,0 if f<b else f-b+1,w)
        if not o.level(u):
            continue
        t=o.cmp(u,end)
        if t>0 or t==0 and i!=len(p):
            return False
    return True


@lru_cache(16384)
def solve(p: Row,b=2,n=None,x=None):
    if not flat(p,b) or last(p)!=len(p):
        return
    if b==2:
        n=x=ONE
    if not n or not x or not (y:=red(p,b,x)) or x>=y or log_head(y)!=y:
        return
    if not safe(p,b,o.read_standard(y)):
        return
    ans=times(n,y)
    assert standard(ans)
    return ans


def passive(p,b,x,read):
    if not flat(p,b) or not any(f==1 for f,g in p[b:]):
        return
    r=last(p)
    if r<len(p) and (y:=red(p,b,x)) and (z:=read(p[:r])):
        w=tuple((f-r if f else 0,g) for f,g in p[r:])
        assert all(f>=0 and g<=1 for f,g in w)
        # A private starting letter exists only when a high cut uses it.
        tail=low_tail(w,y,None,z) if any(g for f,g in w) else unary_nf(w)
        return plus(z,tail)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    a=solve(p)
    print(fmt(a) if a else 'OUTSIDE')
