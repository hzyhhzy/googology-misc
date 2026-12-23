"""A high-1 controller replays an entire relative suffix.

See free-replay.zh-CN.md. The lower coordinate of the controller is
the start of the suffix. No row has to satisfy an ancestry condition.
"""
from __future__ import annotations
from arithmetic import times,times_power,next_epsilon,log_head
from free_bms import Row,parse,fmt
from free_pulses import State,ONE,compile_word,action,finish,fee
from free_words import selected
from free_fan import o,KAPPA
from parents import standard


def split(p):
    if not p or len(p[0])!=2:
        return
    b,g=p[-1]
    if b>1 and g==1 and all(not 1<a<b for c in p[b-1:-1] for a in c):
        return b


def low(p: Row,n0: Row,x0: Row):
    """n0,x0 refer to the WHOLE table before the last column."""
    b=split(p)
    if not b or not n0 or not x0:
        return
    t=p[b-1:-1]
    if any(g==1 for f,g in t) or not any(f==1 for f,g in t):
        return
    y=next_epsilon(x0,2)
    return State(times(n0,y),y)


def solve(p: Row,n=None,x=None):
    """n,x refer to the table BEFORE the repeated suffix."""
    b=split(p)
    if not b:
        return
    if b==2:
        n=x=ONE
    if not n or not x or not (program:=compile_word(p[:-1],b,require=False)):
        return
    w,pulses=program
    m=()
    live=False
    for t in w.letters:
        c,z=action(t,pulses)
        if c=='G':
            q=selected(w,lambda v:v==t,2)
            r=o.add(o.read_standard(log_head(q)),KAPPA)
            m=o.maximum(m,o.mul(z,r))
        if c=='L':
            live=True
    if not m and not live:
        return
    m=m or KAPPA
    seed=o.read_standard(x)
    y=finish(m,seed)
    tax=ONE
    for t in w.letters:
        v=fee(t,pulses)
        if o.cmp(v,m)>=0:
            tax=max(tax,finish(v,seed))
    z=times_power(n,times(tax,y))
    assert standard(z) and standard(y) and z>=y
    return State(z,y)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    a=solve(p)
    print((fmt(a.n),fmt(a.x)) if a else 'OUTSIDE')
