"""Read an exterior G,L,H,O word by physical increments of three projections."""
from __future__ import annotations
from functools import lru_cache
from free_bms import Row,fmt,parse,validate
from free_colour import Position,start
from free_fan_length import ONE,State,omega,rounded
from free_flexible import chunks,evaluate,length
from free_separate import diff,read as attach
from free_exterior import cut
from free_visible import eligible
from free_scan import projection as scanned
from free_epsilon import iterate,mixed
from free_activity import last
from arithmetic import head,log_head,times,times_power,plus
from parents import standard


@lru_cache(16384)
def project(p: Row,marks: frozenset[int]):
    """Return a packet, counting the first origin separately from marks."""
    assert 1 not in marks
    parts=chunks(p)
    if not parts:return
    addr={0:0}
    c=[]
    for k,(i,j) in enumerate(parts,1):
        f,g=p[i-1]
        addr[i]=k
        if i==j:
            v=None if g else start(ONE)
        else:
            q=ONE+tuple((a-i+1 if a else 0,b-i+1 if b else 0) for a,b in p[i:j])
            m=frozenset(s-i+1 for s in marks if i<s<=j)
            v=project(q,m)
            if not v:return
        c.append(Position(addr[f],v,i in marks))
    return evaluate(tuple(c))


@lru_cache(8192)
def visible(p: Row,marks: frozenset[int]):
    if not eligible(p):return
    from segments import Computation,Unit
    plan=tuple(Unit(*c) for c in p)
    labels={i:-1 if i in marks else -2 for i,(f,g) in enumerate(p,1) if not f}
    return Computation(plan,2,labels,verify=True).word().counts.get(-1,())


@lru_cache(16384)
def count(p,marks):
    from free_projection import projection
    return projection(p,marks)


def measure(p,kinds):
    if not p:return ((),)*4
    marks={i for i,(f,g) in enumerate(p,1) if not f}
    a=[]
    for letters in ('G','L','H','GLHO'):
        z=count(p,frozenset(i for i in marks if kinds[i-1] in letters))
        if z is None:return
        a.append(z)
    return tuple(a)


def apply(n,x,e,d,h,r):
    """Read a single exposure or an entire cofinal principal increment."""
    assert all(head(t)==t and t<=r for t in (e,d,h,r))
    if r==ONE:
        assert sum(map(bool,(e,d,h)))<=1
        if e:
            y=iterate(x,e)
            return times(n,y),y
        return attach(n,d or h,r),times_power(x,d)
    assert r>ONE and ONE not in (e,d,h)
    if e:
        x=mixed(x,d,e)
        cost=max(x,h)
    else:
        x=times_power(x,d)
        cost=max(d,h)
    return attach(n,cost,max(r,cost)),x


@lru_cache(8192)
def series(p,kinds):
    before=((),)*4
    out=[]
    for i in range(1,len(p)+1):
        now=measure(p[:i],kinds)
        if now is None:return
        out.append(tuple(diff(a,b) for a,b in zip(before,now)))
        before=now
    return tuple(out)


def play(p,kinds,n,x):
    if not (s:=series(p,kinds)):return
    for v in s:n,x=apply(n,x,*v)
    return n,x


def only_head(n,x,c,body):
    """All other low origins are plain O. No tree decomposition needed."""
    v,t,g=body
    z=omega(g)
    if c=='G':
        y=iterate(x,t)
        b=times(n,y) if t==ONE else omega(max(plus(log_head(n),y),rounded(g,y)))
    elif c in 'LH':
        b=attach(n,t,z)
        y=times_power(x,t) if c=='L' else x
    else:
        return plus(n,v),x
    return plus(b,diff(z,v)),y


def at(p,b,n,x,read=None,red=None):
    if not n or not x or len(p[0])!=2 or not (z:=cut(p,b)):return
    q,k=z
    assert all(len(a)<=1 for a in k)
    kinds=tuple(next(iter(a),'-') for a in k)
    if read and red and set(kinds[1:])<={'-','O'}:
        if (m:=read(q)) and (u:=red(q,m)) and (v:=read(q[:last(q)])):
            return only_head(n,x,kinds[0],State(m,u,log_head(v)))
    return play(q,kinds,n,x)


def routes(p,read,red):
    if not p or len(p[0])!=2:return
    for b in range(2,len(p)+1):
        if not cut(p,b):continue
        a=p[:b-1]
        if (n:=read(a)) and (x:=red(a,n)) and (z:=at(p,b,n,x,read,red)):
            assert standard(z[0]) and standard(z[1]) and z[0]>=z[1],(p,b,z)
            yield z,b


if __name__=='__main__':
    from sys import argv
    from free_solver import normalize,simple_red
    p=parse(' '.join(argv[1:]))
    validate(p)
    def read(q):
        if t:=normalize(q,budget=0):return t.answer
    for (n,x),b in routes(p,read,simple_red):
        print(b,fmt(n),fmt(x))
