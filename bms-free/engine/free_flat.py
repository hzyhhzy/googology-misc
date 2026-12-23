"""Two-row tables with one top-level fan and no low exits after its head.

All high targets are either 1 or the fan head b. Apart from (1,1)
at b, low targets are zero or internal. See free-flat.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from functools import lru_cache

from arithmetic import plus, log_head, ordinal_sum
from free_bms import Row, parse, validate, fmt
from free_fan import o,KAPPA
from free_fan_length import State,ONE,L,O,Tagged,omega,cover,rounded,play
from free_forest import Tree,Sweep,weight,red
from free_unary import normalize as unary_nf
from parents import standard
from words import EMPTY,letter,eliminate,join,repeat


def flat(p: Row,b=2):
    if not 1<b<=len(p) or p[b-1]!=(1,1):
        return False
    return all((not f or f>=b) and g in (0,1,b) for f,g in p[b:])


def visible(p: Row,b=2):
    """Last column increasing the head colour."""
    s=b
    for i,(f,g) in enumerate(p[b:],b+1):
        if b<=f<=s:
            s=i
    return s


class Packet(NamedTuple):
    # Main part. Head, and the tag colour when present, are cofinal.
    log_head: Row
    log_size: Row
    log_tags: Row | None
    trail: bool


def boundary(c: Row,y: Row):
    """c starts at 1 with a head, tag type 2, local high type 1."""
    w=o.read_standard(y)
    a,r=Sweep(1),Sweep(1)
    x=w
    t=1
    first=w
    for i,(f,g) in enumerate(c[1:],2):
        v=w if g==2 else o.ONE
        delta=a.enter(i,f,KAPPA if g==1 else v,True)
        raw=r.enter(i,f,v,True)
        if o.level(delta):
            base=o.maximum(x,o.eps(raw)) if g==1 else x
            x=o.collapse(base,delta,1,raw,verify=True)
            t=i
            first=x
        else:
            assert delta==raw
            x=o.mul(x,delta)
    return t,o.encode(first),o.encode(x)


def syntax(c: Row,t: int,y: Row,select: bool,*,tags=True):
    """Keep only tags, or all letters. The final tag is left out in both cases."""
    tail=c[t:]
    q=((0,0),)+tuple((1 if f==1 else f-t+1 if f else 0,int(g==1)) for f,g in tail)
    assert all(f==0 or f==1 or f>t for f,g in tail)
    spans={i+t-1:j+t-1 for i,j in cover(q).items()}
    blocks={}
    cells={}
    i=t+1
    tag=letter(O,2)
    while i<=len(c):
        j=spans.get(i,i)
        if i in spans:
            k=-1-i
            d=tuple((f-i+1 if f else 0,g) for f,g in c[i-1:j])
            blocks[k]=Tagged(d,log_head(y),select,tags)
            out=letter(k,2)
        else:
            f,g=c[i-1]
            assert g!=1 and (f<=1 or f in cells)
            out=EMPTY if select and f==0 else letter(L if f==1 else f,2)
            if g==2:
                out=repeat(out,log_head(y))
        if tags and j<len(c) and c[j-1][1]==2:
            out=join(out,tag)
        cells[i]=out
        i=j+1
    w=EMPTY
    for i in reversed(cells):
        w=eliminate(join(cells[i],w),i)
    assert all(v<=0 for v in w.counts)
    return w,blocks


@lru_cache(4000)
def packet(c: Row,y: Row):
    """Cut a copy of the active prefix off its high targets at 1 and b."""
    assert log_head(y)==y and c[0]==(0,2)
    if len(c)==1:
        return Packet(y,y,None,True)
    t,e,x=boundary(c,y)
    parts=[]
    for select in (False,True):
        n=() if select and t==1 else e
        gamma=log_head(n) if n else ()
        if t<len(c) and c[t-1][1]==2:
            n=plus(n,ONE)
        assert n
        w,blocks=syntax(c,t,y,select)
        z=play(w,blocks,State(n,e,gamma))
        assert z.x==x and omega(z.gamma)==z.n,(c,y,t,e,x,select,z)
        parts.append(z.gamma)
    return Packet(log_head(x),*parts,c[-1][1]==2)


def pulsed(old,cofinal,theta):
    if old is None and cofinal is None:
        return None
    return max(plus(old,theta) if old is not None else (),
               rounded(cofinal,theta) if cofinal is not None else ())


class Stack:
    """A pure low sweep with total length and occurrences of one external colour."""
    def __init__(self,start=()):
        self.regs={0:{}}
        self.stack=[(0,start,None)]

    def put(self,i,f,a: Packet):
        if f:
            carry={f:a.log_head}
            for t in reversed(self.regs):
                reg=self.regs[t]
                if t in carry:
                    cut=t
                    theta=omega(carry[t])
                    carry={q:plus(c,theta) for q,c in reg.items()}
                    self.regs[t]=carry
                else:
                    for q,c in carry.items():
                        reg[q]=max(reg.get(q,c),c)
            self.pulse(cut,theta,a.log_size,a.log_tags)
        else:
            self.stack.append((i,a.log_size,a.log_tags))
        self.regs[i]={f:a.log_head} if f else {}

    def tag(self,i):
        self.stack.append((i,(),()))

    def home(self):
        for t in self.regs:
            if t:
                self.regs[t][0]=self.regs[t].get(0,())
        self.pulse(0,ONE,None,None)

    def pulse(self,cut,theta,co_len,co_col):
        b=()
        c=None
        first=None
        while self.stack and self.stack[-1][0]>=cut:
            first,s,t=self.stack.pop()
            b=max(b,s)
            if t is not None:
                c=t if c is None else max(c,t)
        assert first==cut,(first,cut)
        self.stack.append((cut,pulsed(b,co_len,theta),pulsed(c,co_col,theta)))


def low_tail(w: Row,y: Row,complex_packet: Packet | None,size: Row | None=None):
    """w uses local addresses, high type 1 for single and 2 for double."""
    simple=Packet(log_head(y),log_head(size or y),None,True)
    letters=(Packet((),(),None,False),simple,complex_packet)
    u=0
    for i,(f,g) in enumerate(w,1):
        if g==2 or 0<f<=u:
            u=i
    b=()
    if u:
        r=Stack()
        for i,(f,g) in enumerate(w[:u],1):
            a=letters[g]
            r.put(i,f,a)
            if a.trail and (i<u or g==2):
                r.tag(i)
            if g==2:
                r.home()
        assert len(r.stack)==1
        _,m,z=r.stack[0]
        if z is None:
            # The inner block may have no edge to the outer root.
            b=m
        else:
            assert z
            theta=omega(z)
            b=max(theta,rounded(m,theta))
        if w[u-1][1]==1:
            b=plus(b,ONE)
    r=Stack(b)
    for i,(f,g) in enumerate(w[u:],u+1):
        assert (not f or f>u) and g!=2
        r.put(i,f,letters[g])
        if g==1:
            r.home()
    return ordinal_sum(omega(b) for j,b,z in r.stack)


def solve(p: Row,b=2,n=None,x=None):
    validate(p)
    if not flat(p,b):
        return
    if b==2:
        n=x=ONE
    if not n or not x:
        return
    r=visible(p,b)
    y=red(p[:r],b,x)
    if n>=y:
        return
    if r==len(p):
        return State(y,y,y)
    w=tuple((f-r if f else 0,2 if g==b else g) for f,g in p[r:])
    assert all(f>=0 for f,g in w)
    if not any(g for f,g in w):
        tail=unary_nf(w)
    else:
        c=((0,2),)+tuple((f-b+1 if f else 0,1 if g==b else 2 if g else 0)
                         for f,g in p[b:r])
        q=packet(c,y) if any(g==2 for f,g in w) else None
        tail=low_tail(w,y,q)
    a=plus(y,tail)
    assert standard(a)
    return State(a,y,y)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    z=solve(p)
    print('OUTSIDE' if z is None else (fmt(z.n),fmt(z.x),fmt(z.gamma)))
