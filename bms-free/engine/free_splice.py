"""Join an arbitrary suffix to a prefix by low links to its first column."""
from __future__ import annotations
from arithmetic import head, plus, times, times_power, log_head, exp_omega, translate, next_epsilon
from free_bms import Row
from free_fan import fan
from free_fan_length import solve as solve_fan, rounded, State
from free_box import Box
import free_lift
import free_flat


def candidates(p: Row):
    """B can send a positive edge into A only by its low slot and only to column one."""
    edge=len(p)+1
    one=False
    for i in range(len(p)-1,0,-1):
        f,*g=p[i]
        one|=f==1
        edge=min(edge,min((v for v in g if v),default=edge))
        if f>1:
            edge=min(edge,f)
        if one and i<edge:
            b=tuple(tuple(v-i if v>i else 0 for v in c) for c in p[i:])
            yield i,b


def screens(p: Row):
    """Cuts for which every top exit can be moved left and off the prefix."""
    h=len(p[0])
    if h<2:
        return
    for j in range(len(p)-1,0,-1):
        if any(0<v<=j for c in p[j:] for v in c[:-1]):
            continue
        goals={c[-1] for c in p[j:] if 0<c[-1]<=j}
        seen=set()
        while goals:
            t=max(goals)
            if any(0<v<t for c in p[t:j] for v in c[:-1]):
                break
            seen.add(t)
            goals.remove(t)
            goals.update(c[-1] for c in p[t-1:j] if 0<c[-1]<t)
        else:
            if seen:
                yield j


def clear(p: Row,j: int):
    """Apply only to j from screens. Increasingly early pivots, fixed prefix."""
    q=p
    while t:=max((c[-1] for c in q[j:] if 0<c[-1]<=j),default=0):
        q=Box(q,t,j).result()
    return q


def state(p: Row,n: Row,read):
    h=len(p[0])
    if all(c[0] for c in p[1:]):
        return State(n,n,log_head(n))
    if all(c[0]!=1 for c in p):
        return State(n,((0,)*h,),())
    if fan(p):
        return solve_fan(p)
    if free_lift.domain(p):
        return free_lift.solve(p)
    if (v:=free_flat.solve(p)):
        return v
    for j in screens(p):
        if (m:=read(p[:j])) and (z:=state(p[:j],m,read)):
            return State(n,z.x,z.gamma)
    c=p[-1]
    if len(p)>1 and not any(c):
        if (m:=read(p[:-1])) and (z:=state(p[:-1],m,read)):
            return State(n,z.x,z.gamma)
    if c[0]==1 and sum(c[1:])<=1:
        if (m:=read(p[:-1])) and (z:=state(p[:-1],m,read)):
            x=next_epsilon(z.x) if any(c[1:]) else times_power(z.x,((0,)*h,))
            return State(n,x,log_head(n))


def red_length(n: Row,b):
    """Read the first low zero colour of B as L_1, the other letters as O."""
    cap=exp_omega(b.gamma,len(n[0]))
    assert cap<=b.n
    # Unique tail r with cap + r = N. cap is principal.
    if head(b.n)>cap:
        tail=b.n
    else:
        tail=translate(b.n[len(cap):],-len(cap))
    assert plus(cap,tail)==b.n
    main=plus(log_head(n),b.x)
    if b.gamma:
        main=max(main,rounded(b.gamma,b.x))
    return plus(exp_omega(main,len(n[0])),tail)


def routes(p: Row,read):
    """read(q) returns the solved rank or None, always on shorter tables."""
    h=len(p[0])
    zero=(0,)*h
    for i,b in candidates(p):
        a=read(p[:i])
        if not a:
            continue
        n=read(b)
        if not n:
            continue
        if all(c[0] for c in p[i:]):
            yield times_power(a,n),f'link-all({i})'
        elif log_head(n)==n and a<n:
            yield n,f'link-epsilon({i})'
        elif not p[i][0] and all(c[0] for c in p[i+1:]) and head(n)==n:
            j=next(k for k,c in enumerate(p[i:]) if c[0]==1)
            u=read(b[:j])
            if u and times(plus(u,(zero,)),n)==n:
                yield times_power(a,n),f'link-rest({i})'
        elif p[i][0]==1 and all(c[0]!=1 for c in p[i+1:]):
            if (v:=state(b,n,read)):
                assert v.n==n
                yield red_length(a,v),f'link-first({i})'
