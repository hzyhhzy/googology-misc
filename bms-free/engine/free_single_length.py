"""One low exit, including a passive suffix returning to either of the two heads.

Total for b=2 in domain. See free-single-length.zh-CN.md and
free-single-small.zh-CN.md for the additional cases with a longer prefix.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import plus,times,times_power,log_head,head
from free_bms import Row,parse,fmt,validate
from free_fan import o
from free_flat import Packet,visible,low_tail
from free_fan_length import State,ONE,rounded,omega,solve as fan_length
from free_unary import normalize as unary_nf
from free_weighted import projection as weighted,rank
from free_single import projection,red
import free_limits as lim
from parents import standard


def domain(p: Row,b=2):
    return (bool(p) and len(p[0])==2 and 1<b<=len(p)
            and p[b-1] in ((1,0),(1,1))
            and all((not f or f>=b) and g in (0,1,b) for f,g in p[b:]))


def detach(t: Row,b: int,y: Row):
    """Return the inner copy. Insert a private tag after each outer high packet."""
    addr={0:0,1:0}
    q=[]
    weights={}
    marks=set()
    for j,(f,g) in enumerate(t,b):
        i=len(q)+1
        addr[j]=i
        q.append((addr[f],int(g==b)))
        if g==1:
            weights[i]=y
            if j<b+len(t)-1:
                q.append((0,0))
                marks.add(i+1)
    return tuple(q),weights,marks


@lru_cache(4096)
def packet(t: Row,b: int,y: Row,size=None):
    """The last original slot grows the local head. Its last tag is separate."""
    q,w,m=detach(t,b,y)
    z=weighted(q,w,m)
    if not size or y==size:
        n=rank(q,w)
    elif not any(f and g==1 for f,g in t):
        n=rank(q,{i:size for i in w})
    else:
        # Only used below the formal base. No outer packet controls the head.
        v=lim.evaluate(q,w,lim.Limit(log_head(y)),grey=lim.Limit(log_head(size)))
        assert v.b is not None and v.b==v.gamma and v.x==z.state.x
        n=max(v.x,omega(v.b.value))
    tags,x,gamma=z.state
    assert head(n)==n and head(x)==x
    assert bool(tags)==bool(m) and head(tags)==tags
    if tags:
        assert gamma==log_head(tags)
    return Packet(log_head(x),log_head(n),gamma,t[-1][1]==1)


@lru_cache(4096)
def bounds(t,b,w,y):
    """Suprema of log length, the tag count and log number of gap markers."""
    q,a,m=detach(t,b,y)
    v=lim.Limit(log_head(y),False,False)
    size=lim.evaluate(q,a,v)
    tags=lim.evaluate(q,a,v,m)
    gaps=lim.evaluate(q,a,v,(),grey=v)
    assert size.x==tags.x==gaps.x==w and tags.b is not None and gaps.b is not None
    assert size.b==size.gamma and tags.b==tags.gamma and gaps.b==gaps.gamma
    return lim.mx(size.b,lim.Limit(log_head(w))),tags.b.exp(),gaps.b


def small(t,b,w,y,n):
    if not ONE<w<omega(w) or head(log_head(y))!=log_head(y):
        return
    size,tags,gaps=bounds(t,b,w,y)
    h=max(w,tags.value,gaps.value)
    if h<=w or head(h)!=h:
        return
    # For every d<y and r<w the logarithmic cost of r gaps is < h.
    attained=gaps.outer or head(gaps.value)!=gaps.value
    scale=lim.Limit(log_head(gaps.value),attained,attained)
    if scale.add(lim.Limit(log_head(w))).exp().value>h:
        return
    return omega(max(plus(log_head(n),h),rounded(size.value,h)))


def active(p,b,n,x):
    """The last low action of this prefix reaches b."""
    v=projection(p,b)
    y=red(p,b,x)
    if not v or not y:
        return
    if o.level(v.local) or log_head(y)==y and x<y:
        return times(n,y),y
    if all(f for f,g in p[b:]):
        return times_power(n,o.encode(v.raw)),y
    if not any(g==1 for f,g in p[b-1:]):
        q=tuple((f-b+1 if f>=b else 0,int(g==b)) for f,g in p[b-1:])
        local=fan_length(q)
        assert local and omega(local.gamma)==local.n
        return omega(max(plus(log_head(n),local.x),rounded(local.gamma,local.x))),y
    if not any(g==1 and f for f,g in p[b-1:]):
        # The outer high columns are all (0,1). With no incoming high
        # edges their effect on length agrees with that of (1,0).
        q=tuple((f-b+1 if f>=b else 0,int(g==b)) for f,g in p[b-1:])
        marks={i for i,(f,g) in enumerate(p[b-1:],1) if g==1}
        marked=weighted(q,marks=marks)
        z=max(marked.state.n,marked.state.x)
        assert z==head(z)
        gamma=log_head(fan_length(q).n)
        return omega(max(plus(log_head(n),z),rounded(gamma,z))),y
    if a:=small(p[b-1:],b,o.encode(v.local),y,n):
        return a,y
    return


def tail(p,b,r,y,m):
    w=tuple((f-r if f else 0,2 if g==b else g) for f,g in p[r:])
    assert all(f>=0 for f,g in w)
    if not any(g for f,g in w):
        return unary_nf(w)
    z=packet(p[b-1:r],b,y,m) if any(g==2 for f,g in w) else None
    return low_tail(w,y,z,m)


def solve(p: Row,b=2,n=None,x=None):
    validate(p)
    if not domain(p,b):
        return
    if b==2:
        n=x=ONE
    if not n or not x:
        return
    r=visible(p,b)
    a=active(p[:r],b,n,x)
    if not a:
        assert b>2
        return
    m,y=a
    if r==len(p):
        return State(m,y,log_head(m))
    if m!=y and any(g==b for f,g in p[r:]) and any(f and g==1 for f,g in p[b-1:r]):
        # For large inputs a packet can itself take part in an active pulse.
        if o.level(projection(p[:r],b).local):
            assert b>2
            return
    ans=plus(m,tail(p,b,r,y,m))
    assert standard(ans)
    return State(ans,y,log_head(m))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    z=solve(p)
    if z:
        print('X',fmt(z.x))
        print('N',fmt(z.n))
    else:
        print('OUTSIDE')
