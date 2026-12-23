"""Treat a closed fan with an incoming high edge as a single root operation.

The first low edge may be reset to 0 or 1 by later high cuts.
"""
from __future__ import annotations
from typing import NamedTuple

from free_bms import fmt,parse,Row,validate
from free_fan import o,KAPPA
from free_forest import Sweep,Tree,weight,FIRST
import free_port
from free_words import Word,EMPTY,selected
from free_scan import step,bad,Obstruction
from free_words import length
from free_local import boundary
from free_open import E
from arithmetic import plus,times,times_power,log_head
from parents import diagonal,standard


ONE=diagonal(2,1)


class Pulse(NamedTuple):
    on: tuple          # if low parent is 1, increment the epsilon index
    off: tuple         # cost if low parent is 0
    active_off: bool=False
    on_cost: tuple=()


def finish(z,x):
    return o.encode(free_port.phi(z,x))


class State(NamedTuple):
    n: Row
    x: Row


def chunks(p: Row,start=2):
    """Find disjoint fans, with no incoming edges except at their first columns."""
    last={}
    for i,c in enumerate(p,1):
        for a in c:
            last[a]=i
    pulses={}
    i=start
    while i<len(p):
        if p[i-1] in ((0,1),(1,1)):
            end=0
            d=()
            sweep=Sweep(i)
            for j in range(i+1,len(p)+1):
                f,g=p[j-1]
                if (f and f<i) or g not in (0,i):
                    break
                end=max(end,last.get(j,0))
                z=sweep.enter(j,f,KAPPA if g else o.ONE,True)
                if o.level(z):
                    d=o.add(d,z)
                    if end<=j:
                        m=weight(p,Tree(i,j,()))
                        pulses[i]=(j,Pulse(m,d))
            # A reset one step to the right of this head.
            if i+2<=len(p) and p[i+1]==(i+1,i+1) and p[i] in ((0,i),(1,i)) and (
                last.get(i+1,0)<=i+2 and last.get(i+2,0)<=i+2
            ):
                op=Pulse(FIRST,FIRST,True) if p[i][0] else Pulse(KAPPA,KAPPA,False,KAPPA+KAPPA)
                pulses[i]=(i+2,op)
            # Arbitrary positive marked body. Both settings of the low cell
            # must certify a uniform operation.
            end=0
            for j in range(i+1,len(p)+1):
                f,g=p[j-1]
                if f<i or (g and g<i):
                    break
                end=max(end,last.get(j,0))
                if end>j or j<=pulses.get(i,(0,))[0]:
                    continue
                t=ONE+tuple((a-i+1,h-i+1 if h else 0) for a,h in p[i:j])
                if (off:=free_port.key(t)) and (on:=free_port.key(free_port.on(t))):
                    pulses[i]=(j,Pulse(on,off))
        i=pulses.get(i,(i,))[0]+1
    return pulses


def compile_word(p: Row,start=2,*,require=True,double=False):
    """Use a negative second coordinate as the name of a pulse."""
    if not (1<start<=len(p)) or len(p[0])!=2:
        return
    table=chunks(p,start)
    if not table and require:
        return
    w=EMPTY
    i=len(p)
    ends={j:b for b,(j,v) in table.items()}
    while i>=start:
        if i in ends:
            i=ends[i]
            c=(p[i-1][0],-i)
        else:
            c=p[i-1]
        if bad(i,w):
            if not double or c[1] or isinstance(w:=boundary(i,c,w),Obstruction):
                return
            # The count bound also holds in every constituent ideal.
            if length(w,2)>E:
                return
        else:
            w=step(i,(c,),w,h=2)[c]
        i-=1
    if any(max(t)>1 for t in w.letters):
        return
    if double and length(w,2)>E:
        return
    return w,{-b:v for b,(j,v) in table.items()}


def action(tok,pulses):
    f,g=tok
    if not g:
        return 'L' if f else 'O',()
    if g==1:
        return ('G',KAPPA) if f else ('H',())
    op=pulses[g]
    return ('G',op.on) if f else ('G' if op.active_off else 'D',op.off)


def fee(tok,pulses):
    f,g=tok
    if g<0 and f and pulses[g].on_cost:
        return pulses[g].on_cost
    return action(tok,pulses)[1]


def play(w: Word,pulses,state: State):
    letters={k:action(k,pulses) for k in w.letters}
    todo=[w]
    n,x=state
    while todo:
        v=todo.pop()
        if v is EMPTY:
            continue
        if v.kind=='join':
            todo.extend(reversed(v.data))
            continue
        if v.kind=='atom':
            c,z=letters[v.data[0]]
            if c=='O':
                n=plus(n,ONE)
            elif c in 'LH':
                n=times_power(n,ONE)
                if c=='L':
                    x=times_power(x,ONE)
            else:
                y=finish(z,o.read_standard(x))
                price=fee(v.data[0],pulses)
                n=times(n,y if z==price else finish(price,o.read_standard(x)))
                if c=='G':
                    x=y
            continue
        assert v.kind=='ideal'
        counts={t:selected(v,lambda u:u==t,2) for t in v.letters}
        terms={t:letters[t] for t in v.letters}
        def count(c):
            return max((a for t,a in counts.items() if letters[t][0] in c),default=())
        if not count('GD'):
            e=count('LH')
            x=times_power(x,count('L'))
            if not e:
                n=plus(n,count('O'))
            else:
                n=times_power(n,e)
                for u,k in v.data:
                    a=selected(u,lambda t:t==(0,0),2)
                    if a:
                        n=max(n,times_power(a,max(log_head(k),e)))
            continue
        r=o.read_standard(x)
        m=()
        for t,(c,z) in terms.items():
            if c=='G':
                m=o.maximum(m,o.mul(z,o.read_standard(log_head(counts[t]))))
        if m:
            x=finish(m,r)
            cost=x
        else:
            x=times_power(x,count('L'))
            cost=()
        for t,(c,z) in terms.items():
            if c=='D':
                q=tuple(u for u in z if o.cmp((u,),m)>=0)
                if q:
                    # A nonempty prefix >= m swallows every smaller incoming step.
                    cost=max(cost,times(finish(z,r),counts[t]))
        assert cost
        n=times_power(n,cost)
    assert standard(n) and standard(x) and n>=x
    return State(n,x)


def solve(p: Row,start=2,n=None,x=None):
    if start==2:
        n=x=ONE
    if not n or not x:
        return
    if a:=compile_word(p,start,double=True):
        return play(*a,State(n,x))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    ans=solve(p)
    if ans:
        print('N',fmt(ans.n),'X',fmt(ans.x))
    else:
        print('OUTSIDE')
