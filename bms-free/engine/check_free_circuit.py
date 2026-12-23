"""Replay finite epsilon-zero witnesses and compare with known ranks."""
from __future__ import annotations
from collections import Counter
import json
from pathlib import Path
from random import Random
from sys import argv
from free_bms import expand,fmt,parse,tables
from free_circuit import Certificate,live,search,strip,verify
from free_solver import normalize
from parents import diagonal
from free_activity import last

c=Counter()
rng=Random(478012)
e=diagonal(2,2)


def packet(p,j,k):
    """Append a closed low tree to column j, no later edge into its body."""
    assert not p[j-1][1]
    body=tuple((rng.randrange(j,i),0) for i in range(j+1,j+k+1))
    return p[:j]+body+tuple(tuple(x+k if x>j else x for x in v) for v in p[j:])


def check(p,a=None,depth=3,copies=1):
    c["input"]+=1
    f,g=p[-1]
    if 0<g<=f:
        expected=last(strip(p[:-1],g))>=f-g+1
        assert live(p)==expected
        c["independent"]+=1
    w=search(p,depth,copies)
    if w:
        assert verify(p,w)
        assert not verify(p,Certificate(w.steps,w.width,w.chain+((1,1),)))
        c["certificate"]+=1
        c["expansions"]+=len(w.steps)
        c["depth",len(w.steps)]+=1
        c["multi"]+=int(any(k>1 for _,k in w.steps))
    if a is not None:
        c["known"]+=1
        c["large"]+=int(a>=e)
        assert (w is not None)==(a>=e),(p,a,w)
    return w


def test_packets(p,a,full):
    for j,(f,g) in enumerate(p,1):
        if g or not full and rng.randrange(25):continue
        q=packet(p,j,1)
        if z:=normalize(q,budget=0):
            assert (z.answer>=e)==(a>=e),(p,a,q,z.answer)
            c["packet"]+=1
        if rng.randrange(12)==0:
            q=packet(p,j,rng.randrange(2,6))
            if z:=normalize(q,budget=0):
                assert (z.answer>=e)==(a>=e),(p,a,q,z.answer)
                c["tree"]+=1


if __name__=='__main__':
    full='--full' in argv
    for k,(answer,_) in json.loads(Path(__file__).with_name('free-2x5.json').read_text()).items():
        p=parse(k)
        a=parse(answer)
        check(p,a)
        test_packets(p,a,full)
    print("2x5",c,flush=True)
    if full:
        for j,p in enumerate(tables(2,6)):
            w=check(p,depth=2)
            if not j%200 or not w and not j%20:
                if z:=normalize(p,budget=0):
                    assert not w or z.answer>=e
                    c["sample"]+=1
                    if not w and z.answer>=e:
                        u=search(p,4,2)
                        assert u and verify(p,u),(p,z)
                        c["extended"]+=1
            if j%100000==99999:print(j+1,c,flush=True)
        print("2x6",c,flush=True)
    for _ in range(6000 if full else 500):
        p=tuple((rng.randrange(i),rng.randrange(i)) for i in range(1,rng.randrange(6,12)))
        w=check(p,depth=2,copies=2)
        if w and len(w.steps)==2 and (z:=normalize(p,budget=0)):
            assert z.answer>=e
            c["random known"]+=1
    print("all",c)
