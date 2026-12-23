"""Strict epsilon bounds for weighted two-row layers.

In a skeleton, weights is the set of low slots that may carry *any*
positive principal below Y.  A failed check is inconclusive.
"""
from __future__ import annotations
from functools import lru_cache
from arithmetic import log_head,times_power,plus,exp_omega,next_epsilon,head
from free_activity import last
from free_bms import Row,validate,fmt,parse
from free_box import Box
from free_fan import o,KAPPA,Sweep
from free_frontier import earliest,diff
from free_projection import projection
from free_threshold import step
from free_squeeze import join,tagged,endpoint,ONE
from free_bms import expand


def cut(p,t):
    """Remove an earlier low prefix and disconnect its low exits."""
    return tuple((max(f-t+1,0),max(g-t+1,0)) for f,g in p[t-1:])


def after(weights,t):
    return frozenset(i-t+1 for i in weights if i>=t)


def openq(p,weights):
    """Erase the first slot including its packet. Expose every g=1."""
    return cut(p,2),after(weights|frozenset(i for i,(f,g) in enumerate(p,1) if g==1),2)


def fan_below(p,weights,y,*,border=False):
    if not all(g<=1 for f,g in p):return False
    scan=Sweep()
    cap=o.read_standard(y)
    end=cap[0].body[-1:]
    for i,(f,g) in enumerate(p[1:],2):
        a=scan.enter(i,f,KAPPA if g else cap if i in weights else o.ONE)
        r=o.cmp(a,end)
        if r>0 or (r==0 and (not border or i!=len(p))):return False
    return True


def edges(p,weights,a):
    """A single slot with no low references can be boxed as a whole."""
    q,r=Box(p,a,a).run()
    v=frozenset(r[i] for i,(f,g) in enumerate(p,1) if i in weights or g==a and a in weights)
    return q,v


def folds(p,weights):
    """Isolated intervals. A single incoming address, the first slot."""
    for a,(f,g) in enumerate(p,1):
        if g:continue
        for b in range(a+1,len(p)+1):
            if any(0<v<a for v in p[b-1]):break
            if a==1 and b==len(p):continue
            if any(a<v<=b for c in p[b:] for v in c):continue
            r=cut(p[:b],a)
            old=frozenset(i-a+1 for i in weights if a<=i<=b)
            q=p[:a]+tuple(tuple(t if t<=a else t-b+a for t in c) for c in p[b:])
            new=frozenset({a}|{i if i<a else i-b+a for i in weights if i<a or i>b})
            yield (r,old),(q,new)


def whole(p):
    if not p:return ()
    return projection(p,{i for i,(f,g) in enumerate(p,1) if not f})


@lru_cache(32768)
def small(p: Row,weights: frozenset[int],y: Row):
    """Prove that all such tables have rank strictly below epsilon y."""
    if not y or log_head(y)!=y:raise ValueError("expected an epsilon number")
    assert all(1<=i<=len(p) and not p[i-1][1] for i in weights)
    if not p or not any(g for f,g in p):return True
    if not weights and (n:=whole(p)) is not None:return n<y
    t=min(g for f,g in p if g)
    if t>1:return small(cut(p,t),after(weights,t),y)
    if fan_below(p,weights,y):return True
    targets={g for f,g in p if g}-{f for f,g in p}
    if targets and small(*edges(p,weights,max(targets)),y):return True
    for left,right in folds(p,weights):
        if small(*left,y) and small(*right,y):return True
    if all(f!=1 for f,g in p):
        return small(*openq(p,weights),y)
    return False


def weak(p,weights,y):
    """Prove the relative length contributed by the last slot is <= y."""
    if not p or small(p,weights,y):return True
    t,r=earliest(p,len(p)-1)
    if t>1:
        p=cut(p,t)
        weights=after(weights,t)
        if small(p,weights,y):return True
    if not weights:
        a=whole(p[:-1])
        z=whole(p)
        return a is not None and z is not None and diff(a,z)<=y
    return False


def take(v,j):
    return frozenset(i for i in v if i<=j)


def red_small(p,v,y):
    if small(p,v,y) or all(f!=1 for f,g in p) or fan_below(p,v,y):return True
    for i in range(1,len(p)):
        if all(not a or a>i for c in p[i:] for a in c):
            return red_small(p[:i],take(v,i),y)
    if len(p)>1:
        f,g=p[-1]
        if not g and f<=1 or (f,g)==(0,1):
            return red_small(p[:-1],take(v,len(p)-1),y)
        if (f,g)==(1,1) and all(a!=1 for a,b in p[:-1]) and 1 not in v:
            return next_epsilon(ONE)<y
    return False


@lru_cache(8192)
def grade(p,v,y):
    """0: <y; 1: <=y; 2: <omega^(y+y); 3: <=omega^(y+y); 4: unknown."""
    if small(p,v,y):return 0
    if fan_below(p,v,y,border=True):return 1
    result=4
    if not v and (n:=whole(p)):
        u=exp_omega(plus(y,y),2)
        return 1 if n<=y else 2 if n<u else 3 if n==u else 4
    t=min(g for f,g in p if g)
    if t>1:
        a=grade(cut(p,t),after(v,t),y)
        if a<=1:return a
        if all(not f or f>=t for f,g in p[t-1:]):result=min(a,result)
    targets={g for f,g in p if g}-{f for f,g in p}
    if targets:result=min(result,grade(*edges(p,v,max(targets)),y))
    for i in range(1,len(p)):
        if all(not a or a>i for c in p[i:] for a in c):
            a=grade(p[:i],take(v,i),y)
            b=grade(cut(p,i+1),after(v,i+1),y)
            if a==0 and b<=1:return b
            if max(a,b)<=2:result=min(result,2)
    f,g=p[-1]
    w=take(v,len(p)-1)
    if f<=1 and g<=1:
        prev=grade(p[:-1],w,y)
        if (f,g)!=(1,1):
            if prev<=2:result=min(result,2)
        elif red_small(p[:-1],w,y):
            if prev==0:return 1
            if prev<=2:
                if red_small(p,v,y):result=min(result,2)
                else:result=min(result,3)
    if all(f!=1 for f,g in p):
        a=grade(*openq(p,v),y)
        if a<=1:return 1
    return result


def wide(p,x,y):
    if y!=log_head(y) or len(p)<3 or last(p)!=len(p):return
    q,v=openq(p,frozenset())
    old=take(v,len(q)-1)
    trial=max(x,head(expand(y,1)))
    lo=tagged(p,trial)
    v0=grade(q[:-1],old,y)
    code=grade(q,v,y)
    if code>1 and v0<=2 and any(f==1 for f,g in p[1:-1]) and p[-1][1]!=1:
        if red_small(q[:-1],old,y) and (weak(*openq(q,v),y) or grade(*openq(q,v),y)<=1):
            code=min(code,1 if v0==0 else 3)
    if code<=1:return y,'epsilon'
    if code>3:return
    t=exp_omega(plus(y,y),2)
    z=join(lo,len(p)-1,projection)
    if z and z>=t:
        assert z==t
        return t,'double'
    if p[-1]==(2,1):
        b,m=lo.part(-2)
        r=projection(b,m)
        if r and r>=y:return t,'cofinal-tag'


def active(p,n,x,y):
    if not n or not x or not y or y<=x or len(p)<2 or len(p[0])!=2 or last(p)!=len(p):return
    if p[-1] in ((1,0),(1,1)):
        return times_power(n,ONE if not p[-1][1] else y),y,'direct'
    if y==log_head(y) and (cost:=wide(p,x,y)):
        z,rule=cost
        return times_power(n,z),y,rule
    r=endpoint(p,n,x,y,projection,max(x,head(expand(y,1))))
    if r and r.answer:return r.answer,y,'endpoints'


def solve(p,n,x):
    if not n or not x or len(p)<2 or len(p[0])!=2 or last(p)!=len(p):return
    if (s:=step(p,x,projection)) and (y:=s.answer):
        return active(p,n,x,y)


if __name__=='__main__':
    from sys import argv
    from free_solver import normalize,simple_red
    p=parse(' '.join(argv[1:]))
    validate(p)
    v=normalize(p[:-1])
    if v and (t:=solve(p,v.answer,simple_red(p[:-1],v.answer))):
        print(t[2],'X',fmt(t[1]),'N',fmt(t[0]))
    else:print('UNKNOWN')
