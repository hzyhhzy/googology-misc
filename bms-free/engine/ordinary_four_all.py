"""Complete normalization for the ordinary BM4 domain of width <= 4.

All columns in this module are in absolute parent addresses.  See
ordinary-four-all.zh-CN.md for the cases, and ordinary_four.py for the
variable-height return from a peak.  No enumeration of targets.
"""
from __future__ import annotations
from typing import NamedTuple
from arithmetic import ordinal_sum,units
from ordinary_order import canonical
from ordinary_repeat import same,attach_root
from parents import Row,control,depths,natural,standard,validate
import ordinary_four as f


class Form(NamedTuple):
    d:int
    e:int
    r:int
    i:int
    j:int             # total count of 2 and 3, in contrast to Shape.j
    m:int


def form(p: Row):
    a,b,c,x=p
    i=x.count(3)
    return Form(control(b),c.count(2),control(c),i,i+x.count(2),control(x))


def tail(v,t,m,h):
    return (v,)*t+(1,)*(m-t)+(0,)*(h-m)


def low(p: Row):
    """One tree, d>=r,m. The given table need not be nonstandard."""
    if canonical(p,check=False):
        return p,'standard'
    d,e,r,i,j,m=form(p)
    assert d>=max(r,m)
    if d==r and i>e:
        t=i
        label='equal-height'
    elif j>e and i<e:
        t=j
        label='forward'
    else:
        assert m>r and (i==j and i>=e or j==e)
        t=e
        label='merge-last'
    return p[:2]+(tail(2,t,m,len(p[0])),),label


def tree(p: Row):
    """A single rooted tree in ordinary addresses, 1..4 columns."""
    h=len(p[0])
    if len(p)<3:
        return p,'standard'
    if len(p)==3:
        m=control(p[2])
        if m<=control(p[1]):
            return p,'standard'
        return (p[0],same(1,m,h)),'new-height'
    d,e,r,i,j,m=form(p)
    if m>max(d,r):
        return (p[0],same(1,m,h)),'new-height'
    if r<=d:
        return low(p)
    base=(p[0],same(1,r,h))
    if e==r:
        if m==j and (i==j or m>d):
            return base+(tail(2,i,m,h),),'bypass'
        if i:
            z=f.Shape(h,d,r,i,j-i,m-j)
            assert z.valid()
            return z.answer(),'mixed-four'
        if m>d+1:
            return base+(same(1,d+1,h),same(3,m,h)),'gate'
        if not j or m==d+1:
            return base+(same(1,m,h),),'peak'
        return attach_root(base,p[1:]),'expose'
    if not e:
        return base+(tail(2,i,m,h),),'erase'
    t=e+1
    if j<=t or i==j:
        if not i:
            return base+(tail(2,j,m,h),),'merge-first'
        z,label=low(base+p[2:])
        return z,'repeat-'+label
    assert i<e
    if m==j:
        return base+(tail(2,t,d,h),same(3,m,h)),'split-first'
    if m>d:
        return base+(tail(2,t,m,h),),'split-each'
    return base+(tail(2,t,d,h),tail(3,j,m,h)),'sibling-four'


def classify(p: Row,*,check=True):
    if len(p)>4:
        raise ValueError('at most four columns required')
    if check:
        validate(p)
        if natural(depths(p))!=p:
            raise ValueError('expected original BM4 in parent addresses')
    if not p:
        return (),'empty'
    if any(not c[0] for c in p[1:]):
        q=ordinal_sum(tree(b)[0] for b in units(p))
        label='sum'
    else:
        q,label=tree(p)
    if check:
        assert len(q)<=6 and standard(q) and canonical(q)
    return q,label


def normalize(p: Row):
    return classify(p)[0]
