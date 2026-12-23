"""Cross-check the epsilon-zero decision and the coloured slot recursion."""
from __future__ import annotations
from collections import Counter
import json
from pathlib import Path
from random import Random
from sys import argv

from free_bms import expand,fmt,parse,tables
from free_circuit import search,verify
from free_decide import activated,large,witness,_step
from free_frontier import diff
from free_projection import projection
from free_solver import normalize
from parents import diagonal

EPS=diagonal(2,2)
c=Counter()


def heated(p,t):
    assert not p[t-1][1]
    return p[:t]+((t,t),)+tuple(tuple(j+int(j>t) for j in col) for col in p[t:])


def events(p):
    """Use an independent colour algorithm on actual epsilon-weight packets."""
    for i,(f,_) in enumerate(p,1):
        if f:continue
        m=frozenset((i,))
        active=activated(p,m)
        step=_step(p,m)
        c["colour"]+=1
        for j,(_,g) in enumerate(p,1):
            if g:continue
            q=heated(p,j)
            idx=i+int(i>j)
            y=projection(q,{idx})
            if y is None:continue
            c["heated"]+=1
            assert (y>=EPS)==(j in active),(p,i,j,active,fmt(y))
            b=len(p)-1+int(j<len(p))
            x=projection(q[:b],{idx} if idx<=b else set())
            if x is not None:
                c["increment"]+=1
                assert (diff(x,y)>=EPS)==(j in step),(p,i,j,step,fmt(x),fmt(y))


def known(p):
    z=normalize(p,budget=0) or normalize(p,budget=2)
    return z.answer if z else None


def five(full):
    index=Path(__file__).with_name("free-2x5.json")
    for key,(value,_) in json.loads(index.read_text(encoding="utf8")).items():
        p=parse(key)
        b=large(p)
        assert b==(parse(value)>=EPS),(key,value,b)
        c["five"]+=1
        if b:
            cert=witness(p)
            assert verify(p,cert)
            c["five proof"]+=1
        elif full or c["five"]%40==0:
            events(p)
    print("five",c,flush=True)


def six():
    """Every positive answer gets a path, every negative a standard form."""
    small=[]
    for j,p in enumerate(tables(2,6),1):
        b=large(p)
        if b:
            w=witness(p)
            assert verify(p,w)
            c["six proof"]+=1
            c["depth",len(w.steps)]+=1
        else:
            a=known(p)
            assert a and a<EPS,(p,a)
            small.append(p)
            c["six small"]+=1
        if j%100000==0:print("six",j,c,flush=True)
    assert len(small)==79614
    print("six",c,flush=True)
    return small


def extensions(small,size):
    rng=Random(7337749)
    for it in range(size):
        p=rng.choice(small)
        n=len(p)
        for j in range(n,rng.randrange(n+1,12)):
            f=rng.randrange(j+1) if rng.random()>.25 else 0
            g=rng.randrange(j+1) if rng.random()>.25 else 0
            p+=((f,g),)
        if large(p):
            c["random proof"]+=1
            w=search(p,2) or search(p,4)
            if not w:
                w=witness(p)
                c["late",len(w.steps)]+=1
                if any(k>1 for _,k in w.steps):c["late multiple"]+=1
            assert verify(p,w)
        else:
            c["random small"]+=1
            assert not search(p,2),(p,"false negative")
            if it%80==0:
                assert not search(p,3,2)
                if a:=known(p):
                    assert a<EPS,(p,a)
                    c["random small known"]+=1
        if it%30000==29999:print("extended",it+1,c,flush=True)
    print("extended",c,flush=True)


def example():
    p=parse("00 01 00 32 20 10 30")
    assert known(expand(p,1))<EPS<known(expand(p,2))
    w=witness(p)
    assert verify(p,w) and w.steps[0]==(7,2)
    assert not large(()) and not large(((0,0),))
    assert not large(expand(p,1)) and large(expand(p,2))
    assert activated(parse("00 00 21 10 00 02"),{5})=={1,4,5}


if __name__=="__main__":
    example()
    full="--full" in argv
    five(full)
    if full:
        small=six()
        extensions(small,150000)
