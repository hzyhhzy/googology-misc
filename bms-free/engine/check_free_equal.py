"""Strict comparisons, equality and slot witnesses including large tables."""
from collections import Counter
from random import Random
from sys import argv
from free_bms import tables,expand,turn,parse,fmt
from free_circuit import verify,direct
from free_decide import compare,activated,triggers,strict_witness,large
from free_frontier import diff
from free_projection import projection
from free_solver import normalize
from parents import diagonal

EPS=diagonal(2,2)
c=Counter()
rng=Random(8263981)


def shifted(p,m,b):
    n=len(p)
    f,g=p[-1]
    u=g or f
    if not u or b==n:return
    w=n-u
    q=turn(p)
    marks=m|{i+w for i in m if u<i<n or i==u and not g}
    if n in m:marks|={n+w}

    def restore(boundary):
        return frozenset(i-w if i>=n else i for i in activated(q,marks,boundary))
    a=activated(p,m,b)
    assert a==restore(b),(p,m,b,a,restore(b))
    if b==n-1:
        assert a==restore(n+w-1),(p,m,b,a,restore(n+w-1))
        c['cofinal']+=1
    c['shift']+=1


def hot(p):
    """Use a packet above the complete original rank even on large tables."""
    n=len(p)
    lam=diagonal(2,n+1)
    for i,(f,_) in enumerate(p,1):
        if f:continue
        a=activated(p,{i})
        step=activated(p,{i},n-1)
        for j,(_,g) in enumerate(p,1):
            if g:continue
            q=p[:j]+tuple((j+k,j+k) for k in range(n))
            q+=tuple(tuple(t+n if t>j else t for t in col) for col in p[j:])
            idx=i+n if i>j else i
            y=projection(q,{idx},complete_small=False)
            if y is None:continue
            assert (y>=lam)==(j in a),(p,i,j,a,fmt(y))
            c['heat']+=1
            if large(p):c['heat on large']+=1
            b=n-1+(n if j<n else 0)
            x=projection(q[:b],{idx} if idx<=b else set(),complete_small=False)
            if x is not None:
                assert (diff(x,y)>=lam)==(j in step),(p,i,j,step,fmt(x),fmt(y))
                c['heat relative']+=1


def equality(p):
    s=compare(p)
    c[len(p),s]+=1
    if s<0:
        assert not large(p)
    elif s==0:
        w=direct(p)
        assert w and w.width==len(p) and verify(p,w)
        for k in (0,1,2):assert not large(expand(p,k)),(p,k)
        v=normalize(p,budget=0) or normalize(p,budget=3)
        if v:
            assert v.answer==EPS,(p,v)
            c['equal solver']+=1
    else:
        w=strict_witness(p)
        assert w and verify(p,w) and (w.steps or w.width<len(p)),(p,w)
        c['strict proof']+=1
        if w.steps and w.steps[0][0]==len(p):
            c['strict index',w.steps[0][1]]+=1


def run(full):
    for p in tables(2,4):hot(p)
    print("hot",c,flush=True)
    for p in tables(2,5):
        equality(p)
        for i,(f,_) in enumerate(p,1):
            if not f:
                for b in [4,rng.randrange(4)]:shifted(p,{i},b)
    print("five",c,flush=True)
    if full:
        for j,p in enumerate(tables(2,6),1):
            equality(p)
            if j%100000==0:print(j,c,flush=True)
    for _ in range(20000 if full else 500):
        p=tuple((rng.randrange(i),rng.randrange(i)) for i in range(1,rng.randint(4,11)+1))
        m=frozenset(i for i,(f,g) in enumerate(p,1) if not f and rng.randrange(3))
        if not m:m=frozenset({1})
        shifted(p,m,len(p)-1)
        shifted(p,m,rng.randrange(len(p)))
    print("OK",c)


if __name__=='__main__':
    assert compare(())==-1
    assert compare(parse("00 01 21"))==-1
    assert compare(parse("00 01 22"))==0
    assert compare(parse("00 10 21"))==0
    assert compare(parse("00 01 00 32 20 10 30"))>0
    run("--full" in argv)
