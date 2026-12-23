"""Repeat low-prefix layers, track any selected low zeroes and reconnect
an earlier sequence with no high edge. See free-low-layers.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import plus,times,times_power,log_head,head,units
from free_activity import last
from free_band_colours import Colour,passive
from free_bms import Row,validate,parse,fmt
from free_colour import Position,tail
from free_fan_length import ONE,State,omega,rounded
from free_flexible import length,core,evaluate,profile
from free_limits import Limit,ZERO
from free_low_prefix import Low,frames,price,red,domain
from free_separate import diff
from parents import standard


ROOT=Colour((),ONE,None)


def full(z):
    return State(length(z.packet()),z.x,max(z.gamma or (),log_head(z.x)))


def plain(z):
    return Colour(*profile(z).state)


def inactive(p,b,r,z,marks):
    """Box [1,r] and put the private tag before the low targets r+1..b-1."""
    u=Low()
    ans=()
    addr={}
    fan=[]
    old={}

    def insert(frame,position=None):
        nonlocal ans
        w=u.feed(frame,position)
        assert set(w)<={0}
        if 0 in w:ans=plus(ans,w[0].exp().value)

    def put(i,f,x,g=None):
        if not fan and (not i or i<b):
            a={} if f is None else {f:Limit(log_head(x))}
            if g is not None:a[0]=max(a.get(0,ZERO),Limit(g))
            insert(a,i or None)
            return
        if i:addr[i]=len(fan)+1
        fan.append((f,x,g))
        out={}
        for k in {j for j,_,_ in fan if j is not None and j<b} | {0}:
            layer=tuple(Position(addr.get(a,0),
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
        insert({},1)
    rest=tuple(units(tail(z)))
    for i,(f,g) in enumerate(p[r:],r+1):
        assert not f or f>r
        dest=f or (0 if i in marks else None)
        if g==1:
            put(i,dest,z.x,z.gamma)
            for h in rest:put(0,0,h)
            put(0,1,ONE)
        else:
            put(i,dest,None if g else ONE)
    return Colour(plus(z.n,ans),z.x,z.gamma)


def active(p,b,init,z,marks):
    y=red(p,b,init.x)
    n=z.n
    f,g=p[-1]
    if f==1 and g!=b:
        if n:n=times(n,y) if g else times_power(n,ONE)
    elif n or len(p) in marks:
        a=price(p,b,z.x,y)
        assert a.easy
        v=()
        if marks:
            for _,d in frames(p,b,y,False,colours=False,marks=marks):
                pass
            if 0 in d:v=rounded(d[0].value,a.h)
        n=omega(max(plus(log_head(n),a.h) if n else a.h,v))
    return Colour(n,y,log_head(n) if n else None)


@lru_cache(16384)
def extend(p,b,init,marks):
    """p[0] stands for a known packet. The remaining indices are local."""
    if len(p)==1:return init
    b=min(len(p),b)
    assert domain(p,b)
    r=last(p)
    if r==len(p):
        z=active(p,b,init,extend(p[:-1],b,init,marks),marks)
    else:
        u=extend(p[:r],b,init,marks)
        if r<b:
            z=inactive(p,b,r,u,marks)
        else:
            q=p
            if any(g==b for f,g in p[r:]):
                assert p[b-1][0] and not any(0<f<b for f,g in p[b:r])
                q=p[:b-1]+((1,p[b-1][1]),)+p[b:]
            z=passive(q,b,r,u,marks)
    assert z.x>=init.x and z.n>=init.n and standard(z.n),(p,b,init,z)
    return z


def cuts(p):
    """Enumerate admissible last pieces, widest first."""
    t=0
    hi=set()
    allowed=[]
    for i in range(len(p),1,-1):
        f,g=p[i-1]
        if g>1:hi.add(g)
        if len(hi)>1:break
        if f>1:t=min(t,f) if t else f
        b=next(iter(hi),len(p))
        if b>=i and (not t or t>=i):allowed.append((i-1,b))
    yield from reversed(allowed)


@lru_cache(16384)
def state(p,marks=frozenset(),init=ROOT):
    if not p or len(p[0])!=2:return
    if p==ONE:return init
    for j,b in cuts(p):
        if z:=state(p[:j],frozenset(i for i in marks if i<=j),init):
            def at(a):return a if a<=1 else a-j+1
            q=ONE+tuple((at(f),at(g)) for f,g in p[j:])
            return extend(q,b-j+1,z,frozenset(i-j+1 for i in marks if i>j))


def zeroes(p):
    return frozenset(i for i,(f,g) in enumerate(p,1) if not f and i>1)


def inner(p,selected):
    if z:=state(p,selected-{1}):
        return length(z.packet()) if 1 in selected else z.n


def bridge(p,s,marks,read=inner):
    """Each low exit to 1,...,s-1 is a distinct colour of the suffix."""
    u=Low()
    ans=()
    def insert(frame,position=None):
        nonlocal ans
        w=u.feed(frame,position)
        assert set(w)<={0}
        if 0 in w:ans=plus(ans,w[0].exp().value)
    for i,(f,g) in enumerate(p[:s-1],1):
        assert not g
        insert({f:ZERO} if f or i in marks else {},i)
    q=()
    take={}
    old={}
    for i,(f,g) in enumerate(p[s-1:],s):
        assert not g or g>=s
        q+=((max(0,f-s+1),max(0,g-s+1)),)
        if f<s and (f or i in marks):
            take[f]=take.get(f,frozenset())|{len(q)}
        a={}
        for t,sel in take.items():
            z=read(q,sel)
            if z is None:return
            d=diff(old.get(t,()),z)
            old[t]=z
            if d:
                assert head(d)==d
                a[t]=Limit(log_head(d))
        insert(a)
    return ans


@lru_cache(8192)
def projection(p,selected):
    if not p or not selected:return ()
    if len(p[0])!=2:return
    if any(i<1 or i>len(p) or p[i-1][0] for i in selected):
        raise ValueError('mark only low zeroes')
    if (n:=inner(p,selected)) is not None:return n
    s=min((g for f,g in p if g),default=1)
    if s>1:
        from free_projection import projection as read
        return bridge(p,s,selected,read)


def solve(p):
    if p and len(p[0])==2:
        return projection(p,zeroes(p)|{1})


@lru_cache(4096)
def auto(p,red_only=False):
    from free_box import bypass
    q=bypass(p)
    for v in (p,q) if q!=p else (p,):
        m=frozenset({1})
        if not red_only:m|=zeroes(v)
        if (z:=projection(v,m)) is not None:
            return z


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=solve(p):
        print('N',fmt(v))
        for i in sorted(zeroes(p)|{1}):print(i,fmt(projection(p,frozenset({i}))))
    else:print('OUTSIDE')
