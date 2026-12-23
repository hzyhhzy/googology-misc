"""Limits of relative colour increments of one opened layer.

The opening is omega^v. The exponent v can be a constant or approach a
limit from below. See free-horizon.zh-CN.md and free-flows.zh-CN.md.
"""
from __future__ import annotations
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple
from arithmetic import log_head
from free_bms import Row,parse,fmt,validate
from free_pair import red,flat
from free_fan_length import ONE,omega,L,O,cover
from free_horizon import heads
from free_limits import Limit,Item,ZERO,ONE_L,mx,fee,schedule,dynamic,growth
from free_weighted import cells,Pulse,scan


@dataclass(frozen=True,slots=True,eq=False)
class Word:
    # Only leading exponents of letter counts are required.
    kind: str
    logs: dict
    left: Word|None=None
    right: Word|None=None
    scale: Limit=ZERO


EMPTY=Word('empty',{})


def literal(k):
    return Word('letter',{k:ZERO})


def join(u,v):
    if u is EMPTY:return v
    if v is EMPTY:return u
    a=u.logs.copy()
    for k,z in v.logs.items():
        a[k]=mx(a.get(k),z)
    return Word('join',a,u,v)


def power(u,z: Limit):
    if u is EMPTY or not z.value:return u
    if u.kind=='power':
        z=u.scale.add(z)
        u=u.left
    return Word('power',{k:q.add(z) for k,q in u.logs.items()},u,None,z)


def erase(w,k):
    if k not in w.logs:return w
    t=EMPTY
    todo=[w]
    while todo:
        v=todo.pop()
        if isinstance(v,Limit):
            t=power(t,v)
        elif k not in v.logs:
            t=join(t,v)
        elif v.kind=='join':
            todo.extend((v.right,v.left))
        elif v.kind=='letter':
            t=power(t,ONE_L)
        else:
            assert v.kind=='power'
            todo.extend((v.logs[k].exp(),v.left))
    return t


def pairs(w,k):
    """Log of the maximal order type of disjoint L,k pairs, or None."""
    @lru_cache(None)
    def run(v,waiting):
        if L not in v.logs:
            if k in v.logs:return (ZERO if waiting else None),False
            return None,waiting
        if k not in v.logs:return None,True
        if v.kind=='join':
            x,r=run(v.left,waiting)
            y,r=run(v.right,r)
            return mx(x,y),r
        return (run(v.left,False)[0] or ZERO).add(v.scale),False
    return run(w,False)[0]


def block(c,i,t):
    return tuple(Item(f-i+1 if f else 0,a,m,h) for f,a,m,h in c[i-1:t])


def syntax(c,j):
    q=((0,0),)+tuple((f if f<=1 else f-j+1,int(a is None)) for f,a,m,h in c[j:])
    assert all(f<=1 or f>j for f,a,m,h in c[j:])
    idx={s+j-1:t+j-1 for s,t in cover(q).items()}
    blocks={}
    units={}
    i=j+1
    while i<=len(c):
        if i in idx:
            t=idx[i]
            k=-1-i
            blocks[k]=block(c,i,t)
            units[i]=literal(k)
            i=t+1
        else:
            f,a,m,h=c[i-1]
            assert a is not None and (f<=1 or f in units)
            w=literal(L if f==1 else f) if f or m else EMPTY
            if h is not None:
                assert h==a
                w=join(literal(O),w)
            units[i]=power(w,a)
            i+=1
    w=EMPTY
    for i in reversed(units):
        w=erase(join(units[i],w),i)
    assert all(k<=0 for k in w.logs)
    return w,blocks


class State(NamedTuple):
    mark: Limit|None
    root: Limit
    gamma: Limit|None


def loop(w,blocks,st):
    b,x,gamma=st
    move=L in w.logs
    d=w.logs[L].exp() if move else ZERO
    x2=x.add(d)
    lx=x2.open() if move else x2
    seed=b
    cost=d
    has=b is not None
    ordinary=w.logs.get(O)
    for k,freq in w.logs.items():
        if k>=L:continue
        a=blocks[k]
        if not has and fee(a,None,x) is not None:has=True
        if move:
            seed=mx(seed,fee(a,ZERO,ZERO,ZERO))
            if any(m and z is None for f,z,m,h in a):
                seed=mx(seed,x)
        else:
            seed=mx(seed,fee(a,b or ZERO,lx,gamma))
        alt=pairs(w,k) if move else None
        for i,cut,r,copy in schedule(a,lx):
            if cut==0:
                inc=r.add(freq)
            elif move and cut<i and copy:
                inc=r.add(alt)
            else:continue
            cost=mx(cost,inc.exp().close())
    if not has and ordinary is None:return State(None,x2,None)
    if not cost.value:return State(mx(ordinary,b),x2,gamma)
    m=(seed or ZERO).add(cost)
    if ordinary is not None:
        m=mx(m,ordinary.open().add(cost).close())
    return State(m,x2,m if move else gamma)


def play(c,j,st):
    w,blocks=syntax(c,j)
    todo=[w]
    while todo:
        u=todo.pop()
        if u is EMPTY:continue
        if u.kind=='join':
            todo.extend((u.right,u.left))
        elif u.kind=='power':
            st=loop(u,blocks,st)
        else:
            b,x,g=st
            k=next(iter(u.logs))
            if k==L:
                n=b.add(ONE_L) if b is not None else None
                st=State(n,x.add(ONE_L),n)
            elif k==O:
                st=State(mx(b,ZERO),x,g)
            else:
                t=fee(blocks[k],b,x,g)
                st=State(mx(b,t),x,g)
    return st


def left(c,i,skip=0):
    """First position of the last low-connected component."""
    u=i
    while True:
        if c[i-1].f>skip:u=min(c[i-1].f,u)
        if i==u:return i
        i-=1


def build(p,b,v,select):
    """Open all high-1 packets. Omit the last packet's possible terminal tag."""
    addr={0:0,1:0}
    order={}
    c=[]
    for i,(f,g) in enumerate(p[b-1:],b):
        k=len(c)+1
        addr[i]=k
        order[k]=i
        m=i>b and not addr[f] and (select=='all' or select=='M' and f==1 or
                                   isinstance(select,frozenset) and i in select)
        a=None if g==b else v if g else ZERO
        fresh=v if select=='G' and g==1 else None
        c.append(Item(addr[f],a,m,fresh))
        if g==1 and i<len(p):
            c.append(Item(0,ZERO,select in ('all','D')))
    return tuple(c),order


def physical(c):
    q=tuple((f,int(a is None)) for f,a,m,h in c)
    weights={i:omega(a.value) for i,(f,a,m,h) in enumerate(c,1) if a and a.value}
    return cells(q,weights,())


def parameter(y,exact):
    return Limit(log_head(y),exact,exact)


def absolute(c,order,p,b,y,exact):
    fixed=physical(c)
    if exact:
        pulses=[(e,False) for e in scan(fixed)[0][1:]]
    else:
        src=heads(p,b,y)
        pulses=[]
        for k,i in order.items():
            a,z,big=src[i-b]
            if z:pulses.append((Pulse(k,left(c,k,1),a.row().value),big))
    j=1
    st=State(c[0].grey,c[0].log,c[0].grey)
    for pulse,big in pulses:
        i,a,r=pulse
        end=c[i-1].grey
        if big or (exact and r>y):
            found=end is not None or any(t.mark or t.grey is not None for t in c[:i-1])
            z=Limit(r) if exact else src[order[i]-b].log.row()
            h=z if found else None
        else:
            st=play(c[:i-1],j,st)
            h=growth(c,fixed,pulse,st.mark) if st.mark is not None else None
            if end is not None:
                # A closed epsilon weight can be just equal to the pulse.
                # Its cofinal grey part is then a fresh input, not old stock.
                assert exact and r==y
                from free_weighted import growth as concrete_growth
                seed,cost=concrete_growth(fixed,pulse,ONE)
                assert not seed or seed<cost
                h=mx(h,end.round(Limit(cost)))
            z=Limit(r)
        st=State(h,z,h)
        j=i
    st=play(c,j,st)
    if not exact:
        assert st.root==src[-1].log.row(),(p,y,st,src)
    return st


def relative(p,b,y,select,exact=False):
    v=parameter(y,exact)
    c,order=build(p,b,v,select)
    t=left(c,len(c))
    if t>1 and not dynamic(c[t-1:]):
        return fee(block(c,t,len(c)))
    st=absolute(c,order,p,b,y,exact)
    keep=select=='all' or t==1 and (select=='M' and p[b-1][0]==1 or
                                     isinstance(select,frozenset) and b in select)
    return mx(st.mark,st.root if keep else None)


class Flow(NamedTuple):
    marks: Limit|None
    tags: Limit|None
    gaps: Limit|None
    size: Limit


@lru_cache(16384)
def measure(p: Row,b: int,y: Row,exact=False):
    return Flow(*(relative(p,b,y,s,exact) for s in ('M','D','G','all')))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if (y:=red(p)) and log_head(y) and log_head(y)[-1][0]:
        z=measure(p,2,y)
        for k,w in zip(z._fields,z):
            if w is not None:print(k,fmt(w.value),'closed' if w.outer else 'open')
    else:
        print('OUTSIDE')
