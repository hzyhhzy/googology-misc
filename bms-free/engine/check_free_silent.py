"""Check the rewrites before using them, plus direct term commutations."""
from collections import Counter
from random import Random

import free_silent as s
import free_solver
from free_bms import tables,expand,parse,fmt,control
from free_activity import last
from free_fan import red,fan
import free_colour,free_loose
from check_free_split import answer


def x(p):
    if fan(p):
        return red(p)
    return (free_colour.red(p) or free_loose.red(p)
            or (free_solver.simple_red(p,a) if (a:=answer(p)) else None))


def check(p,c,deep):
    c['input']+=1
    a=b=None
    for rule,choices,op in (('enable',s.overrides,s.enable),('skip',s.reversible,s.skip)):
        for i in choices(p):
            c[rule]+=1
            q=op(p,i)
            a=a or answer(p)
            if a and (d:=answer(q)):
                assert a==d,(rule,i,fmt(p),fmt(q),fmt(a),fmt(d))
                c[rule+'-rank']+=1
            b=b or x(p)
            if b and (z:=x(q)):
                assert b==z,(rule,i,p,b,q,z)
                c[rule+'-red']+=1
            if deep and i+2<len(p):
                for k in range(1,4):
                    r=expand(p,k)
                    u=expand(q,k)
                    f,g=p[-1]
                    cut=g or f
                    if cut and cut<=i and not (op is s.enable and i==cut and g):
                        for j in range(k):
                            t=i+(j+1)*(len(p)-cut)
                            if cut==1 and op is s.enable:
                                root=1+(j+1)*(len(p)-cut)
                                r=r[:t-1]+((root,root),)+r[t:]
                            else:
                                r=op(r,t)
                    assert op(r,i)==u,(rule,i,p,r,u)
                    c['term']+=1
    for v,i in s.silent(p):
        c['silent']+=1
        q=s.erase(p,v,i)
        assert (last(p)>i)==(last(q)>v),(p,v,i,q)
        b=b or x(p)
        if b and (z:=x(q)):
            assert b==z,(v,i,fmt(p),fmt(b),fmt(q),fmt(z))
            c['erase-red']+=1
        if deep and i<len(p):
            f,g=p[-1]
            cut=g or f
            for k in range(1,4):
                r=expand(p,k)
                u=expand(q,k)
                if cut and cut<=v:
                    for j in reversed(range(k)):
                        h=(j+1)*(len(p)-cut)
                        if cut!=1:
                            assert (v+h,i+h) in s.silent(r)
                        r=s.erase(r,v+h,i+h)
                assert s.erase(r,v,i)==u,(p,v,i,r,u)
                c['erase-term']+=1


def generate(r):
    b=r.randint(1,6)
    p=tuple((r.randrange(i),r.randrange(i)) for i in range(1,b))
    high=r.randrange(min(b,2))
    f=r.randrange(b)
    if b>=2 and r.randrange(3)==1:
        f,high=0,1
    p+=((f,high),)
    low=r.randrange(min(b,2) if high else b)
    p+=((low,b if r.randrange(4) or low!=1 else 1),(b+1,b+1))
    for i in range(b+3,b+3+r.randrange(4)):
        opts=list(range(b+1))+list(range(b+3,i))
        if low==high==1 and f==0 and r.randrange(2):
            opts=list(range(i))
        p+=((r.choice(opts),r.choice(opts)),)
    return p


if __name__=='__main__':
    # Keep answers independent of the rules being checked.
    s.reduce=lambda p:p
    s.prune=lambda p:p
    c=Counter()
    for p in tables(2,5):
        check(p,c,True)
    print('small',c,flush=True)
    r=Random(2410)
    for _ in range(3300):
        check(generate(r),c,True)
    print('OK',c)
