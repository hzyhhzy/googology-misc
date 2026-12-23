"""Projection to two distinct low colours after opening edges to the first column.

X denotes the local head and M all original low edges to the outer first
column. Other empty fields are invisible. Rigid addresses survive erasure.
"""
from __future__ import annotations
from typing import NamedTuple
from arithmetic import concat, head, log_head, plus, times_power, units, next_epsilon
from free_bms import Row,parse,fmt,validate
from free_fan import o,KAPPA
from free_fan_length import ONE,L,O,State,Lim,rounded,omega
from free_forest import Sweep,Tree
from free_open import E,finish
from free_open_high import lift
from free_open_nested import (
    RED,ROOT,GREY,W,Packet,Slot,tree,copies,count,pairs,spans,schedule,
)
from free_words import Word, EMPTY, atom, ideal, join, selected, substitute, advance

# A projected packet's state is (M count, X count, log M through last X).
# None for the last field means the core has no M.
class Position(NamedTuple):
    f: int
    data: Packet | None
    mark: bool

    def slot(self):
        return Slot(self.f,self.data)


def packet(word,gamma=None) -> Packet:
    return Packet(word,State(count(word,O),count(word,RED),gamma))


def start(d: Row,paint=False):
    w=ideal(((ROOT,d),(GREY,d))) if paint else copies(ROOT,d)
    return packet(w,d if paint else None)


def tail(z):
    n,x,g=z.state
    if g is None or log_head(n)>g:
        return n
    assert log_head(n)==g
    return concat(*list(units(n))[1:])


def high(c,floor=None):
    """Ensure local packets are bounded and locate the last high reception."""
    actual,opened=Sweep(1),Sweep(1)
    x=o.read_standard(c[0].data.state.x)
    last=1
    active=c[0].data
    seen=False
    for i,(f,z,mark) in enumerate(c[1:],2):
        w=o.read_standard(z.state.x) if z else o.ONE
        raw=actual.enter(i,f,w,True)
        delta=opened.enter(i,f,w if z else KAPPA,True)
        if not raw and o.cmp(o.eps(w),o.maximum(floor or (),o.eps(x)))>0:
            return
        if o.level(delta):
            if floor and o.cmp(x,floor)<0:
                return
            base=x if z else o.maximum(x,o.eps(raw))
            x=o.collapse(base,delta,1,raw,verify=True)
            last=i
            y=o.encode(x)
            assert f and not mark
            active=start(y,seen or bool(z and z.state.gamma is not None))
            if z:
                active=packet(join(active.word,copies(GREY,tail(z))),active.state.gamma)
        else:
            assert raw==delta
            x=o.mul(x,raw)
        seen=seen or mark or bool(z and z.state.n)
    return last,active,o.encode(x)


def maximum(*values):
    return max((v for v in values if v is not None),default=None)


def lg(x):
    return log_head(x) if x else None


def charge(block,b=(),lx=(),gamma=None):
    """Log M in the appended part of a connected interval, or None."""
    stack=[(0,None)]
    for i,cut,weight,z in schedule(tuple(p.slot() for p in block),Lim(lx)):
        if cut==i:
            a=b if z is None else lg(z.state.n)
            if block[i-1].mark:
                a=maximum(a,lx if z is None else log_head(z.state.x))
            stack.append((i,a))
            continue
        q=None
        while stack and stack[-1][0]>=cut:
            first,a=stack.pop()
            q=maximum(q,a)
        assert first==cut
        theta=omega(weight.value)
        if q is not None:
            q=plus(q,theta)
        if z is None:
            q=maximum(q,b,rounded(gamma,theta) if gamma is not None else None)
        elif z:
            if z.state.gamma is not None:
                q=maximum(q,rounded(z.state.gamma,theta))
            if i<len(block):
                q=maximum(q,lg(z.state.n))
        stack.append((cut,q))
    assert len(stack)==1 and stack[0][0]==0
    return stack[0][1]


def loop(u: Word,blocks,old: Packet) -> Packet:
    assert u.kind=='ideal'
    v,(n,x,gamma)=old
    b=lg(n)
    d=count(u,L)
    m=count(u,O)
    if not (u.letters-{L,O}):
        v=advance(u,v,EMPTY,lambda t:int(t==L),2)[0]
        return packet(v,lg(count(v,O)) if d else gamma)
    ks=u.letters-{L,O}
    if not n and not m and not any(
        charge(blocks[k],None,log_head(x),None) is not None for k in ks
    ):
        return start(times_power(x,d))
    seed=b or ()
    cost=d
    lx=Lim(log_head(times_power(x,d)),not d)
    for k in ks:
        block=blocks[k]
        if d:
            seed=max(seed,charge(block))
            if any(z is None and mark for f,z,mark in block):
                seed=max(seed,log_head(x))
        else:
            seed=max(seed,charge(block,seed,lx.value,gamma))
        freq=Lim(log_head(count(u,k)))
        alt=Lim(log_head(pairs(u,k))) if d else None
        for i,cut,w,z in schedule(tuple(p.slot() for p in block),lx):
            if cut==0:
                factor=freq
            elif d and cut<i and z is None:
                factor=alt
            else:
                continue
            cost=max(cost,omega(w.add(factor).value))
    assert cost
    a=plus(seed,cost)
    if m:
        a=max(a,Lim(log_head(m),False).add(Lim(cost)).value)
    if not d:
        return packet(join(v,copies(GREY,omega(a))),gamma)
    *pre,last=units(a)
    assert last>=cost
    cap=copies(GREY,omega(concat(*pre)))
    ans=packet(ideal(((v,omega(d)),(cap,omega(last)))),a)
    assert ans.state.n==omega(a) and ans.state.x==times_power(x,d)
    return ans


def play(u: Word,blocks,old: Packet) -> Packet:
    todo=[u]
    while todo:
        w=todo.pop()
        if w is EMPTY:
            continue
        if w.kind=='join':
            todo.extend(reversed(w.data))
        elif w.kind=='ideal':
            old=loop(w,blocks,old)
        else:
            k=w.data[0]
            v,(n,x,gamma)=old
            if k==O:
                old=packet(join(v,GREY),gamma)
            elif k==L:
                old=packet(ideal(((v,W),)),plus(log_head(n),ONE) if n else None)
            else:
                a=charge(blocks[k],lg(n),log_head(x),gamma)
                if a is not None:
                    old=packet(join(v,copies(GREY,omega(a))),gamma)
    return old


def group(p: Row,t: Tree,d: Row):
    head=t.first
    kids={z.first:z for z in t.children}
    data=[Position(0,start(d),False)]
    address={0:0,1:0,head:1}
    i=head+1
    while i<=t.end:
        f,g=p[i-1]
        if child:=kids.get(i):
            value=calculate(p,child,d)
            if value is None:
                return
            j=child.end
        else:
            value=None if g==head else start(d if g else ONE)
            j=i
            address[i]=len(data)+1
        data.append(Position(address[f],value,f==1))
        i=j+1
    return tuple(data)


def syntax(c,intervals):
    blocks={}
    cells={}
    i=2
    while i<=len(c):
        if i in intervals:
            j=intervals[i]
            k=-1-i
            blocks[k]=tuple(Position(f-i+1 if f else 0,z,m) for f,z,m in c[i-1:j])
            cells[i]=atom(k)
            if z:=c[j-1].data:
                cells[i]=join(cells[i],copies(GREY,tail(z)))
            i=j+1
        else:
            f,z,m=c[i-1]
            assert z and (f<=1 or f in cells)
            target=atom(L if f==1 else f) if f else GREY if m else EMPTY
            cells[i]=substitute(z.word,lambda t:target if t==RED else GREY)
            i+=1
    u=EMPTY
    for i in reversed(cells):
        u=advance(join(cells[i],u),EMPTY,EMPTY,lambda t:int(t==i),2)[0]
    assert all(k<=0 for k in u.letters)
    return u,blocks


def calculate(p: Row,t: Tree,d=E):
    return evaluate(group(p,t,d))


def evaluate(c,floor=None):
    if not c or not (step:=high(c,floor)):
        return
    j,e,x=step
    assert all(f<=1 or f>j for f,z,m in c[j:])
    local=(Position(0,e,False),)+tuple(Position(f if f<=1 else f-j+1,z,m) for f,z,m in c[j:])
    intervals=spans(tuple(a.slot() for a in local))
    assert intervals is not None
    u,blocks=syntax(local,intervals)
    w=play(u,blocks,e)
    assert w.state.x==x
    assert w.state.n<next_epsilon(max(x,o.encode(floor) if floor else ()))
    if log_head(x)==x and (not floor or x>o.encode(floor)):
        assert w.state.gamma in (x,None)
    return w


def delayed(p: Row,b=2):
    """Before the first (b,1), no internal low can reach b and no high reaches 1."""
    if not 1<b<len(p) or len(p[0])!=2 or p[b-1] not in ((0,0),(1,0)):
        return False
    found=False
    for f,g in p[b:]:
        if 1<f<b or g not in (0,1,b):
            return False
        if not found and (f==b or g==1):
            if (f,g)!=(b,1):
                return False
            found=True
    return found


def delayed_value(p: Row,b=2,d=E):
    if delayed(p,b):
        c=group(p,Tree(b,len(p),()),d)
        z=evaluate((Position(0,start(ONE),False),)+c[1:])
        assert z and z.state.x>=d
        return count(z.word,O) if not p[b-1][0] else selected(z.word,lambda _:True,2)


def projection(p: Row,b=2,d=E):
    if p and len(p[0])==2 and b<=len(p) and not p[b-1][1]:
        return delayed_value(p,b,d)
    t=tree(p,b,coloured=True)
    if t and (z:=calculate(p,t,d)):
        return count(z.word,O) if not p[b-1][0] else selected(z.word,lambda _:True,2)


def red(p: Row,b=2,x=None):
    v=projection(p,b)
    if v is not None and (x or b==2):
        return finish(lift(o.read_standard(v)),o.read_standard(x) if x else o.ONE)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    ans=red(p)
    print(fmt(ans) if ans is not None else 'OUTSIDE')
