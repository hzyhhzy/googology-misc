"""Cofinal limits of a weighted fan with unchanging head and variable grey weights.

The externally variable log weight runs up to an open bound. An independent
inner limit is used only for frequencies within an interval or a pulse.
"""
from __future__ import annotations
from typing import NamedTuple
from arithmetic import plus,log_head,times_power,head,units,concat
from free_bms import Row
from free_fan_length import ONE,omega,rounded,alternating,L,O,cover
from words import EMPTY,letter,join,eliminate
import free_weighted as rigid


class Limit(NamedTuple):
    value: Row=()
    outer: bool=True
    inner: bool=True

    def add(self,b):
        if self.inner:
            return Limit(plus(self.value,b.value),b.outer,b.inner)
        if not b.value:
            return self
        *pre,t=units(self.value)
        if head(b.value)<t:
            return self
        # If both tails run up to t, either can attain the supremum
        # after fixing just the outer variable and taking the inner limit.
        outer=b.outer or (self.outer and b.value==t)
        return Limit(plus(concat(*pre),b.value),outer,b.inner)

    def exp(self):
        return Limit(omega(self.value),self.outer,self.inner)

    def close(self):
        return Limit(self.value,self.outer,self.outer)

    def open(self):
        return Limit(self.value,self.outer,False)

    def round(self,t):
        """Applied to outer-only inputs. t is a positive principal."""
        assert self.inner==self.outer and t.inner==t.outer
        if not self.inner:
            return self.add(t)
        v=rounded(self.value,t.value)
        fixed=t.outer or v==self.value
        return Limit(v,fixed,fixed)


ZERO=Limit()
ONE_L=Limit(ONE)


def mx(*ts):
    return max((v for v in ts if v is not None),default=None)


class Item(NamedTuple):
    f: int
    # None is the local high letter. A low packet has a log weight.
    log: Limit|None
    mark: bool
    # If present, there are cofinal extra marked letters in this packet.
    grey: Limit|None=None


class Profile(NamedTuple):
    # Leading exponent of M, exact head count, M exponent through last head.
    b: Limit|None
    x: Row
    gamma: Limit|None


def dynamic(block):
    return any(t.log is None for t in block)


def schedule(block,lx):
    """As in free_fan_length.schedule, with arbitrary independent weights."""
    regs={0:{}}
    for i,(f,a,mark,grey) in enumerate(block,1):
        w=a if a is not None else lx
        if f:
            carry={f:w}
            for t in reversed(regs):
                d=regs[t]
                if t in carry:
                    cut=t
                    u=carry[t]
                    e=u.exp()
                    carry={q:g.add(e) for q,g in d.items()}
                    regs[t]=carry
                else:
                    for q,g in carry.items():
                        d[q]=mx(d.get(q),g)
            yield i,cut,u,a is None
        else:
            yield i,i,w,a is None
        regs[i]={f:w} if f else {}
        if a is None:
            for t in range(1,i+1):
                regs[t][0]=regs[t].get(0,ZERO)
            yield i,0,ZERO,False


def fee(block,b=ZERO,lx=ZERO,gamma=None):
    """Log of a marked count. A fully low block needs no initial dummy."""
    stack=[(0,None)] if dynamic(block) else []
    for i,cut,w,copy in schedule(block,lx):
        if cut==i:
            stack.append((i,mx(b if copy else None,block[i-1].grey,
                            w if block[i-1].mark else None)))
            continue
        a=None
        while stack and stack[-1][0]>=cut:
            first,q=stack.pop()
            a=mx(a,q)
        assert first==cut
        theta=w.exp()
        if a is not None:
            a=a.add(theta)
        if copy:
            a=mx(a,b,gamma.round(theta) if gamma is not None else None)
        elif i>cut and block[i-1].grey is not None:
            a=mx(a,block[i-1].grey.round(theta))
        stack.append((cut,a))
    assert len(stack)==1
    return stack[0][1]


def syntax(c,j):
    """Keep all high and variable slots inside low-connected intervals."""
    q=((0,0),)+tuple((f if f<=1 else f-j+1,int(a!=ZERO)) for f,a,m,h in c[j:])
    assert all(f<=1 or f>j for f,a,m,h in c[j:])
    idx={s+j-1:t+j-1 for s,t in cover(q).items()}
    blocks={}
    cells={}
    i=j+1
    while i<=len(c):
        if i in idx:
            t=idx[i]
            k=-1-i
            block=tuple(Item(f-i+1 if f else 0,a,m,h) for f,a,m,h in c[i-1:t])
            blocks[k]=block
            cells[i]=letter(k,2)
            i=t+1
        else:
            f,a,m,h=c[i-1]
            assert a==ZERO and (f<=1 or f in cells)
            cells[i]=letter(L if f==1 else f,2) if f or m else EMPTY
            i+=1
    w=EMPTY
    for t in reversed(cells):
        w=eliminate(join(cells[t],w),t)
    assert all(k<=0 for k in w.counts)
    return w,blocks


def power(w,blocks,state):
    b,x,gamma=state
    d=w.counts.get(L,())
    x2=times_power(x,d)
    lx=Limit(log_head(x2),True,not d)
    ordinary=None
    seed=b
    cost=Limit(d)
    has=b is not None
    for k,n in w.counts.items():
        if k==L:
            continue
        freq=Limit(log_head(n))
        if k==O or not dynamic(blocks[k]):
            a=ZERO if k==O else fee(blocks[k])
            if a is not None:
                has=True
                ordinary=mx(ordinary,a.add(freq))
            continue
        block=blocks[k]
        if not has and fee(block,None,Limit(log_head(x))) is not None:
            has=True
        if d:
            seed=mx(seed,fee(block,ZERO,ZERO,ZERO))
            if any(mark and v is None for f,v,mark,h in block):
                seed=mx(seed,Limit(log_head(x)))
        else:
            seed=mx(seed,fee(block,b or ZERO,lx,gamma))
        alt=Limit(log_head(alternating(w,k))) if d else None
        for i,cut,a,copy in schedule(block,lx):
            if cut==0:
                bound=a.add(freq)
            elif d and cut<i and copy:
                bound=a.add(alt)
            else:
                continue
            cost=mx(cost,bound.exp().close())
    if not has:
        return Profile(None,x2,None)
    if not cost.value:
        return Profile(mx(ordinary,b),x2,gamma)
    p=(seed or ZERO).add(cost)
    if ordinary is not None:
        p=mx(p,ordinary.open().add(cost).close())
    return Profile(p,x2,p if d else gamma)


def play(w,blocks,st):
    todo=[w]
    while todo:
        u=todo.pop()
        if u is EMPTY:
            continue
        if u.kind=='join':
            todo.extend((u.right,u.left))
        elif u.kind=='power':
            st=power(u,blocks,st)
        else:
            b,x,g=st
            k=next(iter(u.counts))
            if k==L:
                a=b.add(ONE_L) if b is not None else None
                st=Profile(a,times_power(x,ONE),a)
            elif k==O:
                st=Profile(mx(b,ZERO),x,g)
            else:
                t=fee(blocks[k],b,Limit(log_head(x)),g)
                st=Profile(mx(b,t),x,g)
    return st


def finish(c,j,st):
    w,blocks=syntax(c,j)
    return play(w,blocks,st)


def growth(c,physical,pulse,seed):
    """Maximum of the leading costs within a high reception."""
    i,b,y=pulse
    w,groups=rigid.frequencies(physical,pulse)
    cost=Limit(y)
    def freq(a):
        return Limit(y,True,False) if a>=y else Limit(log_head(a))
    for k,cells in groups.items():
        j=-1-k
        block=tuple(Item(u.f,v.log,v.mark,v.grey)
                    for u,v in zip(cells,c[j-1:j-1+len(cells)]))
        seed=mx(seed,fee(block))
        n=freq(w.counts[k])
        alt=freq(alternating(w,k))
        for l,cut,q,copy in schedule(block,Limit(y,True,False)):
            if cut==0:
                f=n
            elif cut<l and copy:
                f=alt
            else:
                continue
            cost=mx(cost,q.add(f).exp().close())
    return seed.add(cost)


def evaluate(p,addresses,v,marks=None,*,grey=None):
    """The caller verifies absence of reception of all variable weights.

    v has either a fixed value or an open end. All weights can be taken
    above all the local high pulse results. The first weight is one.
    """
    assert 1 not in addresses
    fixed=omega(v.value)
    physical=rigid.cells(p,{i:fixed for i in addresses},marks)
    pulses,x=rigid.scan(physical)
    c=tuple(Item(f,None if z is None else v if i in addresses else ZERO,m,
                 grey if i in addresses else None)
            for i,(f,z,m) in enumerate(physical,1))
    st=Profile(None,ONE,None)
    j=1
    for pulse in pulses[1:]:
        i,b,y=pulse
        assert fixed>=y and (v.outer or fixed>y)
        st=finish(c[:i-1],j,st)
        a=growth(c,physical,pulse,st.b) if st.b is not None else None
        st=Profile(a,y,a)
        j=i
    st=finish(c,j,st)
    assert st.x==x
    return st
