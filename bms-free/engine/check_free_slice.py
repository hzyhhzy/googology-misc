"""Cross-check selected small projections even when the full table is large."""
from collections import Counter
from random import Random
from sys import argv
from free_bms import tables,parse,fmt,turn
from free_below import projection,series,through_epsilon
from free_decide import large,large_projection,activated,compare_projection,compare
from free_cnf import ONE,OMEGA,omega,add,encode
from free_frontier import diff
from free_projection import projection as general
from parents import diagonal,standard
from check_free_below import weights_as_columns

EPS=diagonal(2,2)
rng=Random(765478)
c=Counter()


def old(p,m):
    return general(p,m,complete_small=False)


def check(p,m,b):
    y=projection(p,m,b)
    assert large_projection(p,m,b)==(y is None)
    if y:assert standard(y)
    x=old(p,m)
    a=old(p[:b],frozenset(i for i in m if i<=b))
    if x is not None and a is not None:
        z=diff(a,x)
        assert y==(z if z<EPS else None),(p,m,b,y,z)
        sign=(z>EPS)-(z<EPS)
        assert compare_projection(p,m,b)==sign,(p,m,b,z)
        assert through_epsilon(p,m,b)==(z if sign<=0 else None)
        if not sign:c['at threshold',bool(b)]+=1
        c['old step' if b else 'old whole',y is None]+=1
    elif y is not None:
        c['extra step' if b else 'extra whole']+=1
        if not b and c['extra whole']<=4:print('extra',fmt(p),sorted(m),fmt(y),flush=True)
    return y


def singles(full):
    for j,p in enumerate(tables(2,5),1):
        if not full and j%25:continue
        for i,(f,_) in enumerate(p,1):
            if not f:
                m=frozenset({i})
                check(p,m,0)
                check(p,m,4)
        if j%4000==0:print('single',j,c,flush=True)
    print('single done',c,flush=True)


def weighted(p,m,b):
    n=len(p)
    y=projection(p,m,b)
    c['random',y is None]+=1
    if y is not None and large(p):c['small in large']+=1
    w=[ONE]*n
    candidates=[i for i,(_,g) in enumerate(p,1) if not g and all(i not in col for col in p)]
    for i in rng.sample(candidates,min(2,len(candidates))):
        w[i-1]=rng.choice([add(ONE,ONE),OMEGA,add(OMEGA,ONE),omega(OMEGA)])
    w=tuple(w)
    q,h=weights_as_columns(p,w,m)
    b1=len(weights_as_columns(p[:b],w[:b],m)[0])
    z=projection(q,h,b1)
    assert (z is None)==(y is None),(p,m,b,w,q,h,b1,y,z)
    if z is not None:
        value=encode(series(p,w,m,1,b))
        assert z==value,(p,m,b,w,q,h,b1,value,z)
    if q!=p:c['weight',z is None]+=1
    addr={j:1+sum(len(encode(a)) for a in w[:j-1])
          for j,a in enumerate(w,1) if a==ONE}
    a=activated(p,m,b)
    aa=activated(q,h,b1)
    assert all((j in a)==(k in aa) for j,k in addr.items()),(p,m,b,w,q,h,b1,a,aa)
    c['activation']+=len(addr)
    if not any(p[-1]):return
    f,g=p[-1]
    u=g or f
    q=turn(p)
    marks=m|{i+n-u for i in m if u<i<n or i==u and not g}
    if n in m:marks|={len(q)}
    assert projection(q,marks,b)==y,(p,m,b,q,marks,y)
    assert compare_projection(p,m,b)==compare_projection(q,marks,b),(p,m,b,q,marks)
    c['turned']+=1


def examples():
    p=parse('00 11 00 10')
    assert projection(p,{1}) is None
    assert projection(p,{3})==parse('00 10')
    assert projection(p,{3},3)==parse('00 10')
    assert projection(p,{1},len(p))==()
    assert projection((),set())==()
    q=parse('00 11 01')
    assert projection(q,{3}) is None
    assert projection(q,{1},2)==()
    assert through_epsilon(q,{1})==EPS
    assert through_epsilon(q,{3}) is None
    for t,m,b in [(p,{2},0),(p,{0},0),(p,{3},-1),(p,{1},9),(parse('000'),{1},0)]:
        try:projection(t,m,b)
        except ValueError:continue
        raise AssertionError(('bad argument',t,m,b))


if __name__=='__main__':
    examples()
    full='--full' in argv
    singles(full)
    if '--totals' in argv:
        for p in tables(2,6):
            m={i for i,(f,g) in enumerate(p,1) if not f}
            assert compare(p)==compare_projection(p,m),(p,m)
            c['six']+=1
    for j in range(16000 if full else 450):
        n=rng.randint(3,10)
        p=tuple((rng.randrange(i) if rng.randrange(3) else 0,rng.randrange(i)) for i in range(1,n+1))
        m=frozenset(i for i,(f,_) in enumerate(p,1) if not f and rng.randrange(2))
        if not m:m=frozenset({1})
        b=rng.randrange(n)
        weighted(p,m,b)
        if j%7==0 and n<=8:check(p,m,b)
        if j%4000==3999:print('extended',j+1,c,flush=True)
    print("OK",c)
