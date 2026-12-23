"""Head and marked colour projection for a fan with arbitrary rigid weights.

Weights can live on non-high positions, including the head. They need
not be small compared with the head count. See free-weighted.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from arithmetic import head,log_head,plus,translate
from parents import standard
from free_bms import Row,parse,fmt,validate
from free_fan import fan,Sweep,o,KAPPA
from free_fan_length import ONE,L,O,Lim,omega,cover,alternating
from free_colour import Position,Packet,start,charge,syntax,spans,play,packet
from free_open_nested import ROOT,GREY,copies,schedule
from free_words import ideal,selected
from words import letter,join,repeat,eliminate,EMPTY


def weight(c):
    return c.data.state.x if c.data else ONE


def cells(p: Row,weights=None,marks=None):
    """The head is red. By default all other low zeros are marked."""
    if validate(p)!=2 or not fan(p):
        raise ValueError("expected a nonempty fan")
    w=dict(weights or {})
    if any(not 1<=i<=len(p) or p[i-1][1] or not a or
           len(a[0])!=2 or not standard(a) or head(a)!=a for i,a in w.items()):
        raise ValueError("weights must be principal standard tables at low positions")
    if marks is None:
        marks={i for i,(f,g) in enumerate(p,1) if i>1 and f==0}
    else:
        marks=set(marks)
        if any(not 1<i<=len(p) or p[i-1][0] for i in marks):
            raise ValueError("a mark must be on a noninitial low zero")
    return tuple(Position(f,None if g else start(w.get(i,ONE)),i in marks)
                 for i,(f,g) in enumerate(p,1))


class Pulse(NamedTuple):
    index: int
    first: int
    value: Row


def scan(c):
    x=o.read_standard(weight(c[0]))
    a,r=Sweep(),Sweep()
    out=[Pulse(1,1,o.encode(x))]
    for i,col in enumerate(c[1:],2):
        f,z,m=col
        w=o.read_standard(weight(col))
        u=r.enter(i,f,w)
        v=a.enter(i,f,w if z else KAPPA)
        if not o.level(v):
            assert u==v
            x=o.mul(x,u)
            continue
        b=i
        for j in range(i,1,-1):
            if c[j-1].f>1:
                b=min(b,c[j-1].f)
            if j==b:
                break
        start_x=x if z else o.maximum(x,o.eps(u))
        x=o.collapse(start_x,v,1,u,verify=True)
        out.append(Pulse(i,b,o.encode(x)))
    return out,o.encode(x)


def intervals(c,pulse):
    """Isolate exactly the low packets too large to appear in the small program."""
    i,b,y=pulse
    q=((0,0),)+tuple((f if f<=1 else f-b+2,
            int(j<i and f>0 and z is not None and z.state.x>=y))
        for j,(f,z,m) in enumerate(c[b-1:i],b))
    assert all(f>=0 for f,g in q)
    return {s+b-2:t+b-2 for s,t in cover(q).items()}


def frequencies(c,pulse):
    """Principal frequencies. A value >= y stands for a limit up to y."""
    i,b,y=pulse
    spans=intervals(c,pulse)
    words={}
    blocks={}
    j=b
    while j<=i:
        if j in spans:
            t=spans[j]
            assert t<i
            block=tuple(Position(f-j+1 if f else 0,z,m) for f,z,m in c[j-1:t])
            k=-1-j
            if all(p.data for p in block):
                k=O
            else:
                blocks[k]=block
            words[j]=letter(k,2)
            j=t+1
        else:
            f,z,m=c[j-1]
            assert f<=1 or f in words
            w=weight(c[j-1]) if z else y
            if not f:
                w=ONE
            assert w<y or not z or j==i and w==y
            words[j]=repeat(letter(L if f==1 else f,2),log_head(w))
            j+=1
    v=EMPTY
    for j in reversed(words):
        v=eliminate(join(words[j],v),j)
    assert L in v.counts and all(k<=0 for k in v.counts)
    return v,blocks


def limit_log(t,y):
    return Lim(y,False) if t>=y else Lim(log_head(t))


def growth(c,pulse,m):
    """After the last high reception the marked count is omega^(seed+cost)."""
    i,b,y=pulse
    seed,cost=log_head(m),y
    v,blocks=frequencies(c,pulse)
    for k,block in blocks.items():
        seed=max(seed,charge(block))
        freq=limit_log(v.counts[k],y)
        alt=limit_log(alternating(v,k),y)
        for j,cut,w,z in schedule(tuple(p.slot() for p in block),Lim(y,False)):
            if cut==0:
                factor=freq
            elif cut<j and z is None:
                factor=alt
            else:
                continue
            cost=max(cost,omega(w.add(factor).value))
    return seed,cost


def finish(c,j,active):
    local=(Position(0,active,False),)+tuple(
        Position(f if f<=1 else f-j+1,z,m) for f,z,m in c[j:])
    assert all(f<=1 or f>j for f,z,m in c[j:])
    idx=spans(tuple(p.slot() for p in local))
    assert idx is not None
    w,blocks=syntax(local,idx)
    return play(w,blocks,active)


def evaluate(c):
    """The M count is state.n and the head count is state.x."""
    pulses,x=scan(c)
    j=1
    current=c[0].data
    for pulse in pulses[1:]:
        i,b,y=pulse
        before=finish(c[:i-1],j,current)
        assert before.state.x<y
        if before.state.n:
            seed,cost=growth(c,pulse,before.state.n)
            a=plus(seed,cost)
            current=packet(ideal(((ROOT,y),(copies(GREY,omega(seed)),omega(cost)))),a)
            assert current.state.n==omega(a)
        else:
            current=start(y)
        j=i
    out=finish(c,j,current)
    assert out.state.x==x
    return out


def projection(p: Row,weights=None,marks=None):
    return evaluate(cells(p,weights,marks))


def rank(p: Row,weights=None):
    return selected(projection(p,weights).word,lambda _:True,2)


def materialize(p: Row,weights=None):
    """Independent representation of rigid weights by standard tables."""
    out=[]
    addr=[0]
    for v in cells(p,weights,()):
        addr.append(len(out)+1)
        out.append((addr[v.f],0 if v.data else 1))
        out.extend(translate(weight(v)[1:],len(out)-1))
    return tuple(out),tuple(addr)



def partition(p: Row):
    """Cover every high edge not to column one by a proper closed packet."""
    if not p or len(p[0])!=2 or fan(p):
        return
    n=len(p)
    last={}
    for i,col in enumerate(p,1):
        for t in col:
            if t:
                last[t]=i
    ends={n+1:0}
    for a in range(n,0,-1):
        g=p[a-1][1]
        if g>1:
            continue
        if a+1 in ends:
            ends[a]=a
            continue
        if g:
            continue
        m=a
        for j in range(a+1,n+int(a>1)):
            f,t=p[j-1]
            if f<a or 0<t<a:
                break
            m=max(m,last.get(j,0))
            if m<=j and j+1 in ends:
                ends[a]=j
                break
    if 1 not in ends:
        return
    chunks=[]
    i=1
    while i<=n:
        chunks.append((i,ends[i]))
        i=ends[i]+1
    return chunks


def compress(p: Row,read):
    chunks=partition(p)
    if not chunks:
        return
    addr={0:0}
    q=[]
    w={}
    for j,(i,t) in enumerate(chunks,1):
        f,g=p[i-1]
        addr[i]=j
        q.append((addr[f],g))
        if t>i:
            local=ONE+translate(p[i:t],1-i)
            a=read(local)
            if not a:
                return
            assert head(a)==a
            w[j]=a
    return tuple(q),w


def solve(p: Row,read):
    if z:=compress(p,read):
        v=projection(*z)
        return selected(v.word,lambda _:True,2),v.state.x


if __name__=='__main__':
    from sys import argv
    p=parse(argv[1])
    weights={int(a.split('=')[0]):parse(a.split('=')[1]) for a in argv[2:]}
    q=projection(p,weights)
    print('head',fmt(q.state.x),'other',fmt(q.state.n))
    print('rank',fmt(rank(p,weights)))
