"""Low addresses before a two-row fan. High parents are 0, 1 or b.

Cofinal projections of individual physical increments are propagated back
through every earlier low address. See free-low-prefix.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import log_head,plus,times,times_power,head
from free_activity import last
from free_band import packet
from free_bms import Row,parse,fmt,validate
from free_fan_length import ONE,State,omega,rounded
from free_flat import low_tail
from free_flow_length import product_bound
from free_flows import Flow,relative
from free_late import boundary
from free_limits import Limit,ZERO,mx
from free_open_high import lift,difference,specialize
from free_forest import Tree
from free_critical import events
from free_single import layer
from free_stable import BASE,BASE_ORD,o,play
from free_unary import normalize as unary_nf
from parents import standard


# Keys in an increment: low targets 1, ..., b-1. The surviving plain
# letters (including any M at 1) are encoded by 0 and 1 together.
TAG=-1
GAP=-2
TICK=-3


def domain(p,b):
    return 2<=b<=len(p) and len(p[0])==2 and all(g in (0,1,b) for f,g in p)


def cut(p,b):
    """External low addresses will be tracked as distinct ordinary colours."""
    return p[:b-1]+tuple((f if f>=b else 0,g) for f,g in p[b-1:])


def merge(old,extra):
    for k,x in extra.items():
        old[k]=mx(old.get(k),x)


class Low:
    def __init__(self):
        self.regs={}

    def feed(self,frame,position=None):
        """All present colours are cofinal in this step; if one is a
        singleton it is the whole step. Pass the step through lower targets.
        """
        current=frame
        for i in reversed(self.regs):
            prev=self.regs[i]
            if i not in current:
                merge(prev,current)
                continue
            h=current[i].exp()
            a={k:v.add(h) for k,v in prev.items()}
            for j,v in current.items():
                if j==i:continue
                if j==TICK and not v.value:
                    # The initial critical block has one final test.
                    assert j not in a
                    a[j]=v
                else:
                    assert v.value,(prev,current,i)
                    a[j]=mx(a.get(j),v.round(h))
            if TICK in a and len(a)==1:
                # No surviving low instruction can make any test true.
                del a[TICK]
            self.regs[i]=a
            current=a
        if position is not None:
            self.regs[position]=frame.copy()
        return current


def local(p,q,b,y,exact,colours,marks=None):
    s={}
    for i,(f,g) in enumerate(p[b-1:],b):
        if f<b and (colours or f or marks and i in marks):
            s.setdefault(f,set()).add(i)
    a={}
    for f,indices in s.items():
        if v:=relative(q,b,y,frozenset(indices),exact):
            a[f]=v.close()
    if colours:
        for f,key in ((TAG,'D'),(GAP,'G')):
            if v:=relative(q,b,y,key,exact):
                a[f]=v.close()
    return a


def positive(p,b):
    return p[:b-1]+tuple((1 if 0<f<b else f,g) for f,g in p[b-1:])


def frames(p,b,y,exact,*,colours,j=0,ticks=False,marks=None):
    """Relative counts after exposing all high edges to 1.

    The final private tag of an external packet is a separate step.
    """
    q=cut(p,b)
    u=Low()
    if ticks:
        assert not colours and y==BASE and exact
        s=positive(p,b)
        prev=()
    opening=Limit(log_head(y),exact,exact)
    for i,(f,g) in enumerate(p[1:],2):
        if i<b:
            a={f:opening if g else ZERO} if f or colours or marks and i in marks else {}
            if g and colours:a[GAP]=opening
            v=u.feed(a,i)
        else:
            if i<j:continue
            a=local(p[:i],q[:i],b,y,exact,colours,marks)
            if ticks:
                curr=events(s[:i],b,j)
                e=difference(prev,curr)
                prev=curr
                if e:
                    assert len(e)==1 and (i==j)==(e==o.ONE)
                    a[TICK]=Limit(log_head(o.encode(specialize(e,BASE_ORD))))
            v=u.feed(a)
        yield i,v
        if colours and g==1 and i<len(p):
            yield None,u.feed({TAG:ZERO})


@lru_cache(8192)
def measure(p,b,y,exact=False):
    for i,v in frames(p,b,y,exact,colours=True):
        pass
    return Flow(v.get(1),v.get(TAG),v.get(GAP),mx(v.get(0),v.get(1),v.get(TAG)))


def region(p,b):
    if not domain(p,b):return
    z=boundary(cut(p,b),b)
    if not z:return ('stable',b)
    return ('large' if z[1]>BASE else 'critical',z[0])


@lru_cache(8192)
def profile(p,b):
    """First-colour increments, including the test at a critical pulse."""
    if not (info:=region(p,b)):return
    mode,j=info
    critical=mode=='critical'
    if critical:
        tag=layer(cut(p[:j],b),Tree(b,j,())).exact
    steps=[]
    raw=frames(p,b,ONE,True,colours=False,j=j)
    high=frames(p,b,BASE,True,colours=False,j=j,ticks=critical)
    for (i,c),(k,v) in zip(raw,high):
        assert i==k
        r=o.read_standard(c[1].exp().value) if 1 in c else ()
        a=lift(o.read_standard(v[1].exp().value),BASE_ORD) if 1 in v else ()
        if TICK in v:
            e=lift(o.read_standard(v[TICK].exp().value),BASE_ORD)
            assert o.cmp(e,a)<=0,(p,b,e,a,v)
            a=o.maximum(a,o.mul(tag,o.log(e)))
        assert bool(r)==bool(a) and (o.level(a) or r==a),(p,b,i,c,v)
        assert o.cmp(o.support(a,1),o.eps(r))<=0,(p,b,i,c,v)
        steps.append((r,a,p[i-1][1]==1 or i==j and mode!='stable'))
    return tuple(steps)


def red(p,b,x=ONE):
    if x and (v:=profile(p,b)):
        return o.encode(play(v,o.read_standard(x)))


class Price(NamedTuple):
    h: Row
    size: Row
    flow: Flow
    easy: bool


def price(p,b,x,y):
    w=log_head(y)
    from free_separate import diff
    w=diff(log_head(x),w)
    assert head(w)==w and w>ONE
    a=measure(p,b,y)
    assert a.marks and a.marks.exp().value<=w and a.size,(p,b,x,y,w,a)
    z=a.tags.exp().value if a.tags else ()
    g=a.gaps.value if a.gaps and a.gaps.value>=y else ()
    h=max(z,g,w)
    ok=head(h)==h and (product_bound(g,w)<=h or (g and a.gaps.exp().value<=h))
    return Price(h,a.size.value,a,ok)


def active(p,b,y,z):
    n,x,_=z
    f,g=p[-1]
    if f==1 and g!=b:
        return times(n,y) if g else times_power(n,ONE)
    a=price(p,b,x,y)
    assert a.easy,(p,b,y,z,a)
    return omega(max(plus(log_head(n),a.h),rounded(a.size,a.h)))


def passive(p,b,r,z):
    """After an active step inside the fan, including its first location."""
    w=tuple((f-r if f else 0,2 if g==b else g) for f,g in p[r:])
    assert all(f>=0 for f,g in w)
    if not any(g for f,g in w):
        n=unary_nf(w)
    else:
        v=None
        if any(g==2 for f,g in w):
            assert p[b-1][0] and all(not f or f>=b for f,g in p[b:r])
            t=((1,p[b-1][1]),)+p[b:r]
            v=packet(t,b,z.x,z.n)
        n=low_tail(w,z.x,v,z.n)
    return State(plus(z.n,n),z.x,z.gamma)


@lru_cache(8192)
def solve(p,b):
    if len(p)<b:
        from free_band import state
        return state(p)
    if not domain(p,b):return
    if b==2:
        from free_band import state
        return state(p)
    r=last(p)
    if r<b:
        return detached(p,b,r)
    if r<len(p):
        if z:=solve(p[:r],b):return passive(p,b,r,z)
        return
    if not (y:=red(p,b)):return
    if all(f for f,g in p[1:]) or y==red(ONE+tuple((f or 1,g) for f,g in p[1:]),b):
        return State(y,y,log_head(y))
    if z:=solve(p[:-1],b):
        n=active(p,b,y,z)
        if n:
            assert standard(n) and n>=y and n>z.n,(p,b,y,z,n)
            return State(n,y,log_head(n))


def detached(p,b,r):
    """Turn [1,r] into an independent prefix. Resolve the one internal
    high target before interpreting the initial low addresses."""
    from free_band import state
    from free_colour import Position
    from free_flexible import core,evaluate,length
    from free_separate import diff
    root=state(p[:r])
    n,x,gamma=root
    assert head(n)==n and log_head(n)==gamma
    extra=gamma if n>x else None
    u=Low()
    ans=()
    addr={0:0}
    fan=[]
    old={}

    def insert(frame,position=None):
        nonlocal ans
        w=u.feed(frame,position)
        assert set(w)<={0}
        if 0 in w:ans=plus(ans,w[0].exp().value)

    def put(i,f,z,g):
        if i and i<b:
            a={f:Limit(log_head(z))}
            if g is not None:a[0]=Limit(g)
            insert(a,i)
            return
        if i:
            addr[i]=len(fan)+1
        fan.append((f,z,g))
        out={}
        for k in {j for j,_,_ in fan if j<b} | {0}:
            layer=tuple(Position(addr[a] if a>=b else 0,
                       core(v,l if k==0 else None) if v else None,
                       j>1 and a==k) for j,(a,v,l) in enumerate(fan,1))
            h=evaluate(layer)
            count=length(h) if fan[0][0]==k else h.state.n
            inc=diff(old.get(k,()),count)
            old[k]=count
            if inc:
                assert head(inc)==inc,(p,b,i,k,inc)
                out[k]=Limit(log_head(inc))
        insert(out)

    if any(g==1 for f,g in p[r:]):
        insert({0:ZERO},1)
    for i,(f,g) in enumerate(p[r:],r+1):
        assert not f or f>r
        if g==1:
            put(i,f,x,extra)
            if i<b:insert({1:ZERO})
            else:put(0,1,ONE,None)
        else:
            put(i,f,None if g else ONE,None)
    return State(plus(n,ans),x,gamma)

@lru_cache(8192)
def auto(p):
    """Only N and X are passed back across the one-column box rewrites."""
    from free_band import state
    from free_box import bypass
    if not p or len(p[0])!=2:return
    targets={g for f,g in p if g>1}
    if len(targets.intersection(f for f,g in p))>1:return
    q=p if len(targets)<=1 else bypass(p)
    high={g for f,g in q if g>1}
    b=next(iter(high),2)
    if len(high)>1:return
    z=solve(q,b) if b>2 else state(q)
    assert z,(p,q,b)
    return z.n,z.x,('low-prefix' if p==q else 'box-low-prefix')+f'({b})'


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=auto(p):
        print(v[2])
        print('N',fmt(v[0]))
        print('X',fmt(v[1]))
    else:print('OUTSIDE')
