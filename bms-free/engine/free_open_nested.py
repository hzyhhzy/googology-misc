"""Two-row layers with a single external high target and inactive local edges.

A layer exports a binary transfinite word up to mutual embedding (O <= R).
No later column can address a completed inner layer. See free-open-nested.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import concat, head, log_head, plus, times_power, units, next_epsilon
from free_bms import Row, parse, fmt, validate
from free_fan import o
from free_fan_length import ONE, L, O, State, Lim, cover, rounded, omega
from free_forest import Tree, FIRST
from free_open import E, regularize, finish
from free_words import Word, EMPTY, atom, ideal, join, selected, length, substitute, advance

RED='r'
GREY=atom(O)
ROOT=atom(RED)
W=omega(ONE)


def tree(p: Row,b=2,*,coloured=False,plain=False) -> Tree | None:
    """Group local high targets with all positions referencing the group."""
    if not 1<b<=len(p) or len(p[0])!=2 or p[b-1][0]>1 or (not plain and not p[b-1][1]) or p[b-1][1]>1:
        return
    if not coloured and not all(f for f,g in p[1:]):
        return
    last={}
    heads=set()
    for i,(f,g) in enumerate(p[b:],b+1):
        last[f]=last[g]=i
        if g>1:
            heads.add(g)

    def subtree(u):
        if p[u-1][1]!=1 and not (plain and p[u-1][1]==0):
            return
        v=len(p) if u==b else last[u]
        kids=[]
        i=u+1
        while i<=v:
            f,g=p[i-1]
            if 1<f<u or g not in (0,1,u):
                return
            if i in heads:
                z=subtree(i)
                if z is None:
                    return
                kids.append(z)
                v=max(v,z.end)
                i=z.end+1
            else:
                v=max(v,last.get(i,i))
                i+=1
        return Tree(u,v,tuple(kids))
    return subtree(b)


def copies(u: Word,n: Row) -> Word:
    """Pure ordinal power, implemented with multiplicatively indecomposable caps."""
    w=EMPTY
    for term in units(n):
        a=u
        for b in units(log_head(term)):
            a=ideal(((a,omega(b)),))
        w=join(w,a)
    return w


def count(u: Word,k) -> Row:
    return selected(u,lambda t:t==k,2)


def pairs(u: Word,k: int) -> Row:
    """Order type of disjoint L,k pairs for an interleaving word."""
    @lru_cache(None)
    def scan(w,waiting):
        a,b=L in w.letters,k in w.letters
        if not a:
            return (ONE if b and waiting else ()),(waiting and not b)
        if not b:
            return (),True
        if w.kind=='join':
            y,z=scan(w.data[0],waiting)
            t,r=scan(w.data[1],z)
            return plus(y,t),r
        assert w.kind=='ideal'
        h=min(max(c for v,c in w.data if L in v.letters),
              max(c for v,c in w.data if k in v.letters))
        for v,c in w.data:
            if L in v.letters and k in v.letters:
                h=max(h,times_power(scan(v,False)[0] or ONE,log_head(c)))
        return h,False
    return scan(u,False)[0]


class Packet(NamedTuple):
    word: Word
    state: State


def packet(word,gamma):
    return Packet(word,State(length(word,2),count(word,RED),gamma))


def solid(w: Row) -> Packet:
    return Packet(copies(ROOT,w),State(w,w,log_head(w)))


class Slot(NamedTuple):
    # Local low parent, 0 for the original outer 1.
    f: int
    # None denotes a high edge to this layer's head.
    data: Packet | None


def schedule(d: tuple[Slot,...],lx: Lim):
    """Log weights for an isolated connected interval. Index 0 is private."""
    regs={0:{}}
    for i,(f,z) in enumerate(d,1):
        w=lx if z is None else Lim(log_head(z.state.x))
        if f:
            carry={f:w}
            for t in reversed(regs):
                reg=regs[t]
                if t in carry:
                    cut=t
                    weight=carry[t]
                    step=weight.exp()
                    carry={a:c.add(step) for a,c in reg.items()}
                    regs[t]=carry
                else:
                    for a,c in carry.items():
                        reg[a]=max(reg.get(a,c),c)
            yield i,cut,weight,z
        else:
            yield i,i,w,z
        regs[i]={f:w} if f else {}
        if z is None:
            for t in range(1,i+1):
                regs[t].setdefault(0,Lim())
            yield i,0,Lim(),False


def charge(d,b=(),lx=(),gamma=()):
    """Log length of an interval fed from a prefix of length with log b."""
    stack=[(0,())]
    for i,cut,weight,z in schedule(d,Lim(lx)):
        if cut==i:
            stack.append((i,b if z is None else log_head(z.state.n)))
            continue
        q=()
        while stack and stack[-1][0]>=cut:
            first,t=stack.pop()
            q=max(q,t)
        assert first==cut
        theta=omega(weight.value)
        q=plus(q,theta)
        if z is None:
            q=max(q,b,rounded(gamma,theta))
        elif z:
            q=max(q,rounded(z.state.gamma,theta))
            if i<len(d):
                q=max(q,log_head(z.state.n))
        stack.append((cut,q))
    assert len(stack)==1 and stack[0][0]==0
    return stack[0][1]


def loop(u: Word,blocks,old: Packet) -> Packet:
    assert u.kind=='ideal'
    v,(n,x,gamma)=old
    b=log_head(n)
    d=count(u,L)
    m=count(u,O)
    if not (u.letters-{L,O}):
        v=advance(u,v,EMPTY,lambda t:int(t==L),2)[0]
        return packet(v,log_head(length(v,2)) if d else gamma)
    seed=b
    cost=d
    lx=Lim(log_head(times_power(x,d)),not d)
    for k in u.letters-{L,O}:
        block=blocks[k]
        seed=max(seed,charge(block) if d else charge(block,b,lx.value,gamma))
        freq=Lim(log_head(count(u,k)))
        alt=Lim(log_head(pairs(u,k))) if d else None
        for i,cut,w,z in schedule(block,lx):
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
                old=packet(ideal(((v,W),)),plus(log_head(n),ONE))
            else:
                a=charge(blocks[k],log_head(n),log_head(x),gamma)
                old=packet(join(v,copies(GREY,omega(a))),gamma)
    return old


def group(p: Row,t: Tree,d: Row,reader=None):
    """One address per fixed packet, per ordinary column, or per child."""
    head=t.first
    kids={z.first:z for z in t.children}
    data=[Slot(0,solid(d))]
    address={1:0,head:1}
    i=head+1
    while i<=t.end:
        f,g=p[i-1]
        if child:=kids.get(i):
            value=(reader or calculate)(p,child,d)
            if value is None:
                return
            j=child.end
        else:
            value=None if g==head else solid(d if g else ONE)
            j=i
            address[i]=len(data)+1
        data.append(Slot(address[f],value))
        i=j+1
    return tuple(data)


def spans(c):
    q=tuple((f,int(z is None)) for f,z in c)
    try:
        return cover(q)
    except AssertionError:
        return None


def syntax(c,intervals):
    blocks={}
    cells={}
    i=2
    while i<=len(c):
        if i in intervals:
            j=intervals[i]
            k=-1-i
            blocks[k]=tuple(Slot(f-i+1 if f else 0,x) for f,x in c[i-1:j])
            cells[i]=atom(k)
            # The final control may be followed by a grey suffix. Its
            # independent length survives outside the connected interval.
            if z:=c[j-1].data:
                n=z.state.n
                h=omega(z.state.gamma)
                tail=concat(*list(units(n))[1:]) if head(n)==h else n
                cells[i]=join(cells[i],copies(GREY,tail))
            i=j+1
        else:
            f,z=c[i-1]
            assert z and (f<=1 or f in cells)
            target=atom(L if f==1 else f)
            cells[i]=substitute(z.word,lambda t:target if t==RED else GREY)
            i+=1
    u=EMPTY
    for i in reversed(cells):
        u=advance(join(cells[i],u),EMPTY,EMPTY,lambda t:int(t==i),2)[0]
    assert all(k<=0 for k in u.letters)
    return u,blocks


def calculate(p: Row,t: Tree,d=E):
    c=group(p,t,d)
    if c and (idx:=spans(c)) is not None:
        u,blocks=syntax(c,idx)
        return play(u,blocks,c[0].data)


def first(p: Row,t: Tree,d=E):
    """A final high column is the first active local reception."""
    c=group(p,t,d)
    if not c or c[-1].data is not None or spans(c) is not None:
        return False
    return spans(c[:-1]+(Slot(c[-1].f,solid(ONE)),)) is not None


def solve(p: Row,b=2,x=None):
    t=tree(p,b)
    if t and (x or b==2):
        if z:=calculate(p,t):
            r=regularize(o.read_standard(z.state.n))
        elif first(p,t):
            r=FIRST
        else:
            return
        return finish(r,o.read_standard(x) if x else o.ONE)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    ans=solve(p)
    print(fmt(ans) if ans else 'OUTSIDE')
