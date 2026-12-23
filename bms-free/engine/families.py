"""Four-column identities with variable heights. See families.zh-CN.md."""
from __future__ import annotations
from functools import lru_cache
from parents import Row, control, standard, validate, diagonal
from layers import same, following
import flex
import periodic


def above(x: Row, y: Row):
    return periodic.witness(x,y) or flex.witness(x,y)


def candidate(s: Row):
    """Return a proposed target justified from below by one of the lemmas.

    'both' means the lemma proves equality directly. Otherwise an additional
    finite certificate from the input to the output will be checked.
    """
    if len(s)!=4:
        return
    z,v,w,t=s
    h,l,d,r=len(z),control(w),control(v),control(t)
    if h<3 or l<3 or not r or not d or d>=l:
        return
    def col(*entries):
        return tuple(entries)+(0,)*(h-len(entries))
    def uniform(a,j):
        return same(a,j,h)
    def root(j):
        return uniform(1,j)
    seed=(z,root(l))
    if w==uniform(2,l):
        if d+1<r<=l and t[0]<=2 and t[r-1]==1:
            return seed+(root(d+1),uniform(3,r)),'gate',True
        if r==2 and t==col(3,1):
            return seed+(col(2,1),),'low-chain',True
        if r==2 and t==col(2,1):
            return seed+(v,uniform(3,l),col(3,1)),'iterate',True
        if t==col(2) or (r==d and t==uniform(2,r)):
            final=col(3) if r==1 else uniform(3,r)
            return seed+(v,uniform(3,l),final),'remove-first',False
        if 2<=r<=d+1 and t[0]<=2 and t[r-1]==1:
            return seed+(root(r),),'peak',False
    # The outermost nonzero edge of H goes to a. The first m-1 go to v.
    e=sum(x==2 for x in w)
    m=e+1
    if (not 0<=e<l or d<e or w!=col(*(2,)*e,*(1,)*(l-e))
            or r<=m or t[m-1]!=2 or t[r-1] not in (1,2)):
        return
    if t[r-1]==2:
        first=col(*(2,)*m,*(1,)*max(0,d-m))
        return seed+(first,uniform(3,r)),('split' if e else 'redirect')+'-first',False
    if d>=m:
        first=col(*(2,)*m,*(1,)*(r-m))
        return seed+(first,),('split' if e else 'redirect')+'-each',False


@lru_cache(8192)
def identify(s: Row):
    validate(s)
    result=candidate(s)
    if result:
        q,reason,both=result
        if standard(q) and (both or above(s,q)):
            return q,reason
    return None
