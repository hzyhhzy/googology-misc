"""A family of four columns with varying control in the final column.
See ordinary-four.zh-CN.md. All matrices here use absolute parent addresses.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, covers, depths, expand, natural, standard
import ordinary_order as order
from ordinary_repeat import same, attach_root, repeat


class Shape(NamedTuple):
    h: int
    d: int
    r: int
    i: int
    j: int
    l: int

    @property
    def m(self):
        return self.i+self.j+self.l

    @property
    def f(self):
        return self.i+self.j+int(self.l>0)

    def valid(self):
        return (2<=self.d<self.r<=self.h and 1<=self.i
                and min(self.j,self.l)>=0 and self.j+self.l>=1
                and self.f<=self.d and self.m<=self.r)

    def raw(self):
        if not self.valid():
            raise ValueError(self)
        h,d,r,i,j,l=self
        return (same(0,0,h),same(1,d,h),same(2,r,h),
                (3,)*i+(2,)*j+(1,)*l+(0,)*(h-self.m))

    def stem(self):
        return (same(0,0,self.h),same(1,self.r,self.h),
                (2,)*self.i+(1,)*(self.f-self.i)+(0,)*(self.h-self.f))

    def answer(self):
        s=self.stem()
        if self.l==1:
            return s
        if self.m<=self.d:
            return attach_root(s,self.raw()[1:])
        q=s+(same(1,self.d+1,self.h),)
        if self.m>self.d+1:
            q+=(same(4,self.m,self.h),)
        return q

    def base(self):
        return self._replace(j=self.j-int(self.l==0),l=1)


def shape(p: Row):
    if len(p)!=4:
        return None
    c=p[-1]
    z=Shape(len(c),control(p[1]),control(p[2]),c.count(3),c.count(2),c.count(1))
    return z if z.valid() and z.raw()==p else None


def identify(p: Row):
    z=shape(p)
    if z is not None:
        x=z.answer()
        assert order.canonical(x) and standard(x)
        return x


def shapes(h):
    for d in range(2,h):
        for r in range(d+1,h+1):
            for i in range(1,d+1):
                for j in range(d-i+1):
                    for l in range(int(j==0),r+1-i-j):
                        z=Shape(h,d,r,i,j,l)
                        if z.valid():
                            yield z


def write(dst,part,anchor):
    """Put the first vertex of part at anchor, then append its remaining columns."""
    delta=len(dst)-1
    for c in part[1:]:
        dst.append(tuple(0 if not y else anchor if y==1 else y+delta for y in c))


def upper(z: Shape,k: int):
    """Return (table,image) for raw[k] <= table. The middle cases use raw <= answer."""
    h,d,r,i,j,l=z
    p=z.raw()
    if l!=1 and z.m<=d:
        return z.answer(),(1,4,5,6)
    dest=list(z.answer()[:4]) if z.m>d+1 else [p[0]]
    pos=[]
    entry=expand(p,1)[3]
    for index in range(k+1):
        a=len(dest)
        pos.append(a)
        count=2*(k-index)+1
        if z.m>d+1:
            for _ in range(count):
                dest.append(same(len(dest),z.m-1,h))
            dest.append(same(len(dest),d,h))
        elif l==1:
            write(dest,expand(z.stem(),count),a)
            dest.append(same(a,d,h))
        else:
            v=a
            for _ in range(count):
                write(dest,z.stem(),v)
                dest.append(same(v,d,h))
                v=len(dest)
        b=len(dest)
        dest.append(same(b,r,h))
        pos.extend((b,b+1))
        if index<k:
            dest.append(tuple((0,a,b,b+1)[v] for v in entry))
    return tuple(dest),tuple(pos)


def put_stem(t: Row,a: int,z: Shape):
    """Repeat the active branch and apply the lower inequality of the base case."""
    u=repeat(t,a+1,a+3)
    # Weakening nonessential entries in the copy leaves a fresh base case.
    v=u[:a+2]+(u[a+2][:z.f]+(0,)*(z.h-z.f),)+u[a+3:]
    assert covers(v,u,range(1,len(v)+1))
    assert control(t[a-1])<=z.d
    assert not any(any(a<y<=a+3 or (y==a and j>z.d+1) for j,y in enumerate(c,1))
                   for c in v[a+3:])
    base=z.base().raw()
    assert v[a:a+3]==tuple(tuple(y+a-1 if y else 0 for y in c) for c in base[1:])
    out=list(t[:a])
    write(out,z.stem(),a)
    out.extend(tuple(y+2 if y>a else y for y in c) for c in t[a:])
    return tuple(out)


def lower(z: Shape,k: int):
    """(weakened table, positions, source index) bounding answer[k] from above."""
    p=z.raw()
    if z.l==1:
        return expand(p,k),tuple(x for t in range(k+1) for x in (2+3*t,3+3*t)),k
    if z.l==0:
        index=max(1,k)
        t=put_stem(expand(p,index),1,z)
        return t,tuple(range(1,len(expand(z.answer(),k))+1)),index
    t=expand(p,k+1)
    if z.m>z.d+1:
        duplicated=repeat(t,2,4)
        base=z.base().raw()
        middle=base+(same(1,z.d+1,z.h),)+tuple(same(5+w,z.m-1,z.h) for w in range(k))
        pos=(1,2,3,4)+tuple(7+3*w for w in range(k+1))
        assert covers(middle,duplicated,pos)
        low=z.stem()+(same(1,z.d+1,z.h),)+tuple(same(4+w,z.m-1,z.h) for w in range(k))
        assert low==expand(z.answer(),k)
        return low,tuple(range(1,len(low)+1)),k+1
    for j in range(k,-1,-1):
        t=put_stem(t,1+3*j,z)
    length=5 if z.m<=z.d else 3
    return t,tuple(1+5*j+a for j in range(k+1) for a in range(length)),k+1


def verify(z: Shape,k: int):
    if k<0 or not z.valid():
        raise ValueError((z,k))
    p=z.raw()
    q=z.answer()
    assert natural(depths(p))==p and shape(p)==z and identify(p)==q
    hi,pos=upper(z,k)
    assert standard(hi) and order.canonical(hi)
    if hi==q:
        assert covers(p,q,pos)
    else:
        assert hi<q and covers(expand(p,k),hi,pos)
    lo,pos,_=lower(z,k)
    assert natural(depths(lo))==lo
    assert covers(expand(q,k),lo,pos),(z,k,q,lo,pos)
    return True

def with_leading_peak(z: Shape):
    return attach_root(z.stem()[:2],z.raw()[1:])


def leading_case(p: Row):
    """An additional [a]_r immediately before the low branch."""
    if len(p)!=5:
        return None
    z=shape(p[:1]+tuple(tuple(y-int(y>1) for y in c) for c in p[2:]))
    if z is not None and with_leading_peak(z)==p:
        return leading_answer(z)


def leading_answer(z: Shape):
    q=z.answer()
    if z.m<=z.d+1:
        return q
    return q[:4]+(same(4,z.r,z.h),)+q[4:]


def leading_high(z: Shape,k: int):
    assert z.m>z.d+1
    h,d,r,i,j,l=z
    p=with_leading_peak(z)
    q=leading_answer(z)
    # Lower bound by repeating one active prefix.
    u=repeat(expand(p,k+1),3,5)
    v=list(z.base().raw())
    pos=[1,3,4,5]
    for t in range(k+1):
        v.append(same(1 if not t else len(v)-1,d+1 if not t else z.m-1,h))
        v.append(same(len(v),r,h))
        pos.extend((8+4*t,9+4*t))
    assert covers(tuple(v),u,pos)
    low=z.stem()+tuple(tuple(y-int(y>1) for y in c) for c in v[4:])
    assert low==expand(q,k)
    # Upper bound with a peak before each link of the auxiliary chain.
    hi=list(q[:4])
    im=[]
    for t in range(k+1):
        a=len(hi)
        im.extend((a,a+1))
        for _ in range(2*(k-t)+1):
            w=len(hi)
            hi.extend((same(w,r,h),same(w,z.m-1,h)))
        hi.append(same(len(hi),d,h))
        b=len(hi)
        hi.append(same(b,r,h))
        im.extend((b,b+1))
        if t<k:
            hi.append((b+1,)*i+(b,)*j+(a,)*(l-1)+(0,)*(h-z.m+1))
    return tuple(hi),tuple(im)


def verify_leading(z: Shape,k: int):
    p=with_leading_peak(z)
    q=leading_answer(z)
    assert leading_case(p)==q and standard(q)
    assert covers(z.raw(),p,(1,3,4,5))
    if z.m>z.d+1:
        hi,im=leading_high(z,k)
        assert standard(hi) and order.canonical(hi) and hi<q
        assert covers(expand(p,k),hi,im)
    elif z.l!=1 and z.m<=z.d:
        s=attach_root(z.stem()[:2],q[1:])
        assert covers(p,s,(1,2,5,6,7))
        assert s[1]==s[2] and s[3][0]==3  # repeat the first child of q
    else:
        hi,pos=upper(z,k)
        assert standard(hi) and hi<q
        pos=tuple(v for t in range(k+1) for v in (
            pos[3*t],pos[3*t]+1,pos[3*t+1],pos[3*t+2]))
        assert covers(expand(p,k),hi,pos)
    return True


class Nested(NamedTuple):
    """a, H=[a]_r, v=[H]_d, T=[v]_l, x=(T^i,v^j,H^(m-i-j))."""
    h:int
    r:int
    d:int
    l:int
    m:int
    i:int
    j:int

    def valid(self):
        return (1<=self.d<min(self.m,self.l) and max(self.m,self.l)<=self.r<=self.h
                and 0<=self.i and 0<=self.j and self.i+self.j<self.d)

    def pair(self):
        h,r,d,l,m,i,j=self
        assert self.valid()
        stem=(same(0,0,h),same(1,r,h))
        x=(4,)*i+(3,)*j+(2,)*(m-i-j)+(0,)*(h-m)
        p=stem+(same(2,d,h),same(3,l,h),x)
        return p,stem+(same(2,m,h),)

    def upper(self,k):
        h,r,d,l,m,i,j=self
        p,q=self.pair()
        hi=list(q[:2])
        im=[1]
        tail=(1,)*(r-m+1)+(0,)*(h-r)
        for b in range(k+1):
            v=len(hi)
            im.append(v)
            for _ in range(2*(k-b)+1):
                hi.append((len(hi),)*(m-1)+tail)
            hi.append(same(len(hi),d,h))
            w=len(hi)
            hi.append(same(w,l,h))
            im.extend((w,w+1))
            if b<k:
                hi.append((w+1,)*i+(w,)*j+(v,)*(m-1-i-j)+tail)
        return tuple(hi),tuple(im)

    def verify(self,k):
        p,q=self.pair()
        assert natural(depths(p))==p and nested_case(p)==q
        assert covers(q,p,(1,2,5)) and standard(q)
        t,im=self.upper(k)
        assert order.canonical(t) and standard(t) and t<q
        assert covers(expand(p,k),t,im)
        return True


def nested_case(p: Row):
    if len(p)!=5:
        return None
    z=Nested(len(p[0]),*map(control,p[1:]),p[-1].count(4),p[-1].count(3))
    if z.valid():
        raw,q=z.pair()
        if p==raw:
            return q

def siblings(h,d,r,e,j,m,via=0):
    """Direct siblings, or a short initial route through the preceding column."""
    if not 0<=via<e<e+1<j<m<=d<r<=h:
        raise ValueError('require 1 <= e, e+1 < j < m <= d < r <= h')
    a=same(0,0,h)
    def tail(y,i,n):
        return (y,)*i+(1,)*(n-i)+(0,)*(h-n)
    p=(a,same(1,d,h),tail(2,e,r),(3,)*via+tail(2,j,m)[via:])
    q=(a,same(1,r,h),tail(2,e+1,d),tail(3,j,m))
    return p,q


def sibling_case(p: Row):
    if len(p)!=4:
        return None
    h,d,r,e,j,m=len(p[0]),control(p[1]),control(p[2]),p[2].count(2),p[3].count(2),control(p[3])
    via=p[3].count(3)
    j+=via
    if not 0<=via<e<e+1<j<m<=d<r<=h:
        return None
    raw,q=siblings(h,d,r,e,j,m,via)
    if raw!=p:
        return None
    from periodic import Frame
    import flex
    assert standard(q) and flex.check(p,q,Frame((),(1,3,4),6))
    return q


def check_siblings(h,d,r,e,j,m,k,via=0):
    """The upper certificate has a fixed period; expand k for the lower bound."""
    import flex
    from surgery import split_at
    p,q=siblings(h,d,r,e,j,m,via)
    assert sibling_case(p)==q and order.canonical(q)
    a=expand(q,k)
    for i in range(k,-1,-1):
        a=split_at(a,3*i+2,e,retain=d)
        assert a is not None
    pos=tuple(6*i+j for i in range(k+1) for j in (1,2,3,4))
    assert flex.cover_at(a,expand(p,2*k+1),pos)
    return True
