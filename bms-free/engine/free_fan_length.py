"""Full rank for two-row tables in which every high target equals 1.

See free-fan-length.zh-CN.md. No requirement on the low pointers.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import plus, head, log_head, exp_omega, times_power, units, concat
from free_bms import Row, validate, fmt, parse
from free_fan import islands, trace, fan
from parents import diagonal, standard
from words import Word, EMPTY, join, letter, eliminate

ONE=diagonal(2,1)
L=-1
O=0


def omega(a):
    return exp_omega(a,2)


def initial(p: Row):
    """Last high reception. No subsequent low edge can enter positions 2..stop."""
    info=trace(p)
    t=next((i for i in range(len(p),0,-1) if info[i-1].high()),1)
    start=info[t-1].red()
    assert all(f>t or f<=1 for f,g in p[t:])
    return t,State(start,start,log_head(start))


def cover(p: Row):
    """Minimal low-connected closed intervals, with overlapping ones merged."""
    possible=sorted(islands(p),key=lambda j:j[1]-j[0])
    needed=[]
    for i,(f,g) in enumerate(p,1):
        if g:
            ab=next((r for r in possible if r[0]<=i<=r[1]),None)
            if not ab:
                raise AssertionError(('missing interval',i,p))
            needed.append(ab)
    segments=[]
    for a,b in sorted(needed):
        if segments and segments[-1][1]>=a:
            a,z=segments.pop()
            b=max(b,z)
        segments.append((a,b))
    return dict(segments)


def syntax(p: Row):
    """An ordinary one-row word, whose negative letters denote whole intervals."""
    spans=cover(p)
    blocks={}
    cells={}
    t=2
    while t<=len(p):
        if t in spans:
            b=spans[t]
            k=-1-t
            blocks[k]=tuple((f-t+1 if f else 0,g) for f,g in p[t-1:b])
            cells[t]=k
            t=b+1
        else:
            f,g=p[t-1]
            assert not g and (f<2 or f in cells)
            cells[t]=L if f==1 else f
            t+=1
    w=EMPTY
    for t in reversed(cells):
        w=eliminate(join(letter(cells[t],2),w),t)
    assert all(c<=0 for c in w.counts)
    return w,blocks


class Lim(NamedTuple):
    """A monotone ordinal function's supremum and whether it is attained."""
    value: Row=()
    closed: bool=True

    def add(self,y):
        if self.closed:
            return Lim(plus(self.value,y.value),y.closed)
        if not y.value:
            return self
        terms=list(units(self.value))
        if head(y.value)<terms[-1]:
            return self
        return Lim(plus(concat(*terms[:-1]),y.value),y.closed)

    def exp(self):
        return Lim(omega(self.value),self.closed)


def rounded(gamma: Row,theta: Row) -> Row:
    """Least left multiple of a principal theta at least gamma."""
    q=list(units(gamma))
    if not q or q[-1]>=theta:
        return gamma
    while q and q[-1]<theta:
        q.pop()
    return concat(*q,theta)


class Tagged(NamedTuple):
    """Optional weighted positions followed by a private colour (see free_flat)."""
    body: Row
    log_weight: Row
    select: bool
    tags: bool=True


def schedule(d: Row | Tagged,lx: Lim,ending=None):
    """Yield (cut, log of exponent of replay, source) for each elementary instruction.

    Internal addresses are 1..len(d), the extra dummy at address 0.
    Non-incoming low edges of weight x replace the red occurrences of a copy.
    """
    regs={0:{}}
    tagged=isinstance(d,Tagged)
    body=d.body if tagged else d
    for i,(f,g) in enumerate(body,1):
        fixed=tagged and g==2
        if fixed:
            g=0
        if ending and i==len(d):
            assert f and not g
            w=Lim(ending)
        else:
            w=Lim(d.log_weight) if fixed else lx if g else Lim()
        if f:
            carry={f:w}
            cut=f
            for t in reversed(regs):
                z=regs[t]
                if t in carry:
                    cut=t
                    w0=carry[t]
                    step=w0.exp()
                    carry={a:c.add(step) for a,c in z.items()}
                    regs[t]=carry
                else:
                    for a,c in carry.items():
                        z[a]=max(z.get(a,c),c)
            yield i,cut,w0,'packet' if g else 'low'
        else:
            yield i,i,w,'copy' if g else 'zero'
        regs[i]={f:w} if f else {}
        if fixed and d.tags and i<len(body):
            yield i,i,None,'tag'
        if g:
            # The private extra low control points to the dummy.
            for t in range(1,i+1):
                regs[t][0]=max(regs[t].get(0,Lim()),Lim())
            yield i,0,Lim(),'dummy'


class State(NamedTuple):
    n: Row       # total length
    x: Row       # red count
    gamma: Row   # log length through the cofinal red part


@lru_cache(8192)
def charge(d: Row, b: Row, lx: Row, gamma: Row,ending=None) -> Row:
    """Log length of the result of an interval, starting at log total b."""
    select=isinstance(d,Tagged) and d.select
    stack=[(0,None if select else ())]
    for i,cut,weight,kind in schedule(d,Lim(lx),ending):
        if kind=='zero':
            stack.append((i,None if select else weight.value))
        elif kind=='tag':
            stack.append((i,()))
        elif kind=='copy':
            stack.append((i,b))
        else:
            tail=None
            first=None
            while stack and stack[-1][0]>=cut:
                first,t=stack.pop()
                if t is not None:
                    tail=t if tail is None else max(tail,t)
            assert first==cut,(d,cut,first)
            theta=omega(weight.value)
            if tail is not None:
                tail=plus(tail,theta)
            if kind=='packet':
                tail=max(tail or (),b,rounded(gamma,theta))
            stack.append((cut,tail))
    assert len(stack)==1 and stack[0][0]==0 and stack[0][1] is not None,(d,stack)
    return stack[0][1]


def alternating(u: Word,k: int) -> Row:
    """Maximum order type of greedily chosen L,k pairs in u."""
    @lru_cache(None)
    def run(w,waiting):
        if not (L in w.counts or k in w.counts):
            return (),waiting
        if w.kind=='letter':
            if L in w.counts:
                return (),True
            return (ONE if waiting else ()),False
        if w.kind=='join':
            a,v=run(w.left,waiting)
            b,z=run(w.right,v)
            return plus(a,b),z
        assert w.kind=='power'
        if L not in w.counts:
            return (ONE if waiting else ()),False
        if k not in w.counts:
            return (),True
        a,_=run(w.left,False)
        return times_power(a or ONE,w.power),False
    return run(u,False)[0]


def power(w: Word,blocks,state: State) -> State:
    assert w.kind=='power'
    n,x,gamma=state
    u=w.left
    count=w.counts
    if set(count)=={O}:
        return State(plus(n,count[O]),x,gamma)
    b=log_head(n)
    cost=count.get(L,())
    seed=max(b,log_head(u.counts[O]) if O in u.counts else ())
    x2=times_power(x,cost)
    if cost:
        lx=Lim(log_head(x2),False)
    else:
        lx=Lim(log_head(x))
    for k,c in count.items():
        if k>=L:
            continue
        d=blocks[k]
        seed=max(seed,charge(d,(),(),()) if not lx.closed
                 else charge(d,b,lx.value,gamma))
        freq=Lim(log_head(c))
        alt=Lim(log_head(times_power(alternating(u,k) or ONE,w.power))) if L in count else None
        for _,cut,m,kind in schedule(d,lx):
            if cut==0:
                bound=m.add(freq)
            elif alt is not None and kind=='packet':
                bound=m.add(alt)
            else:
                continue
            cost=max(cost,omega(bound.value))
    assert cost
    result=plus(seed,cost)
    return State(omega(result),x2,result if L in count else gamma)


def play(w: Word,blocks,state: State):
    todo=[w]
    while todo:
        y=todo.pop()
        n,x,gamma=state
        if y is EMPTY:
            continue
        if y.kind=='join':
            todo.extend((y.right,y.left))
        elif y.kind=='power':
            state=power(y,blocks,state)
        else:
            k=next(iter(y.counts))
            if k==O:
                state=State(plus(n,ONE),x,gamma)
            elif k==L:
                state=State(times_power(n,ONE),times_power(x,ONE),plus(log_head(n),ONE))
            else:
                b=charge(blocks[k],log_head(n),log_head(x),gamma)
                state=State(omega(b),x,gamma)
    return state


def solve(p: Row) -> State | None:
    if not fan(p):
        return
    t,state=initial(p)
    q=p[:1]+tuple((f-(t-1) if f>1 else f,g) for f,g in p[t:])
    w,blocks=syntax(q)
    ans=play(w,blocks,state)
    assert ans.x==trace(p)[-1].red(),(p,w,ans)
    assert standard(ans.n) and ans.x<=ans.n
    return ans


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    v=solve(p)
    print('UNKNOWN' if not v else (fmt(v.n),fmt(v.x),fmt(v.gamma)))
