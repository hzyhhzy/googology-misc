"""Single final high cut inside a root fan. See free-lift.zh-CN.md."""
from __future__ import annotations
from typing import NamedTuple
from free_bms import Row, validate, fmt, parse
from free_fan import KAPPA, o, fan, trace, Sweep
from parents import standard,diagonal
from free_fan_length import State, solve as solve_fan, power, syntax, charge, omega
from free_bms import restart
from free_rotate import options
from arithmetic import log_head, plus, next_epsilon
from words import repeat

E0=diagonal(2,2)

EPS=o.collapse(o.ONE,KAPPA,1,o.ONE,verify=True)
NEXT=o.collapse(KAPPA,o.regular(2),2,o.ONE,verify=True)


class Cut(NamedTuple):
    head: tuple
    trial: tuple
    fixed: tuple
    delta: tuple
    first: int


def reach(p: Row):
    """Registers of [u,n), including the number of occurrences of its head."""
    if len(p)<3 or not fan(p[:-1]):
        return
    f,u=p[-1]
    if not f>=u>1:
        return
    s=Sweep()
    for i,(a,g) in enumerate(p[1:-1],2):
        w=KAPPA if g else o.ONE
        s.enter(i,a,w)
        if i==u:
            s.cells[u][-1]=w
    carry={f:o.ONE}
    for t in range(f,u,-1):
        if t in carry:
            carry={q:o.mul(c,carry[t]) for q,c in s.cells[t].items()}
    if u not in carry:
        return
    trial=carry[u]
    head=s.cells[u][-1]
    fixed=NEXT if o.level(trial) or o.level(head) else EPS
    carry={u:fixed}
    for t in range(u,1,-1):
        if t in carry:
            first=t
            carry={q:o.mul(c,carry[t]) for q,c in s.cells[t].items() if q>0}
    return Cut(head,trial,fixed,carry.get(1,()),first)


def domain(p: Row):
    return len(p)>1 and fan(p[:-1]) and p[-1][1]>1


def solve(p: Row):
    validate(p)
    if not domain(p):
        return
    v=reach(p)
    f,u=p[-1]
    if v is None:
        q=restart(p) if f<u else next(q for q,b,s in options(p,lower=True))
        return solve_fan(q)
    if o.level(v.delta):
        x=trace(p[:-1])[-1].x
        assert o.cmp(v.delta,KAPPA)>0
        z=o.collapse(x,v.delta,1,EPS,verify=True)
        a=o.encode(z)
        assert standard(a)
        return State(a,a,a)
    s=v.first
    base=solve_fan(p[:s-1])
    if v.delta:
        assert v.delta==EPS and v.fixed==EPS
        q=p[:1]+tuple((f-s+2 if f>1 else f,g) for f,g in p[s-1:-1])
        w,blocks=syntax(q)
        for k,d in blocks.items():
            i=-k-1+s-2
            assert not (i<=u<i+len(d) or i<f<i+len(d)),(p,i,d,u,f)
        assert -1 in w.counts
        return power(repeat(w,E0),blocks,base)
    if not any(g for f,g in p[s-1:-1]):
        a=plus(base.n,E0)
    else:
        body=tuple((f-s+1 if f else 0,g) for f,g in p[s-1:-1])
        d=body+((u-s+1,0),)
        lam=E0 if v.fixed==EPS else next_epsilon(base.x,2)
        b=charge(d,log_head(base.n),log_head(base.x),base.gamma,lam)
        a=omega(b)
    assert standard(a)
    return State(a,base.x,base.gamma)


def result(p: Row):
    v=solve(p)
    return v.n if v else None


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    v=reach(p)
    if v:
        print(*(o.show(a) for a in v[:-1]),v.first)
    print(fmt(out) if (out:=result(p)) else 'UNKNOWN')
