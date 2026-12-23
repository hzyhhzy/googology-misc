"""Check the root-count calculation, the total-rank algorithm and packet accounting."""
from __future__ import annotations
from collections import Counter
from itertools import product
from random import Random

from arithmetic import next_epsilon
from free_bms import expand,turn,control,marked,parse,fmt
from free_fan import trace,red,Entry,steps,o
from free_fan_length import solve,State,charge,ONE
from free_local import solve as local
from free_peak import peak,normalize as peak_nf
from marked_fast import solve as marked_nf
from parents import standard
from words import EMPTY,letter,join,repeat,eliminate,rename,length
from arithmetic import times_power,log_head


def cases(n,p=((0,0),)):
    if len(p)==n:
        yield p
        return
    for c in product(range(len(p)+1),range(2)):
        yield from cases(n,p+(c,))


def check(p,d,terms=True):
    d['inputs']+=1
    v=solve(p)
    x,n=v.x,v.n
    effects=trace(p)
    assert standard(n) and x<=n<next_epsilon(x),(p,v)
    if (s:=local(p)):
        assert s==(n,x),(p,v,s)
        d['word']+=1
    if marked(p):
        assert marked_nf(p).answer==n,(p,v)
        d['marked']+=1
    if peak(p):
        assert peak_nf(p)==n,(p,v)
        d['peak']+=1
    if not terms or len(p)==1:
        return
    if not p[-1][1] and p[-1][0]>1:
        last=()
        for j in (0,1,2):
            q=expand(p,j)
            u=solve(q)
            assert last<u.n<n,(p,j,u,v)
            assert u.x<x if effects[-1].alpha else u.x==x
            last=u.n
            d['terms']+=1
        assert solve(turn(p))==v,p
        d['turn']+=1
    if p[-1][1] and p[-1][0]:
        a=effects[-2].red()
        for _ in range(2):
            t=Entry(p[-1][0],False,o.read_standard(a),True)
            b=tuple(steps([Entry(f,g) for f,g in p[1:-1]]+[t]))[-1].red()
            if effects[-1].alpha:
                assert a<b<x,(p,a,b,x)
            else:
                assert a==b==x
            a=b
            d['seam']+=1


def expanded_packet(d,w):
    """Independent relative word. -1 is red, -2 is unselected, 0 is the dummy."""
    y=EMPTY
    for i in range(len(d),0,-1):
        f,g=d[i-1]
        a=f or -2
        part=join(rename(w,{-1:a}),letter(0,2)) if g else letter(a,2)
        y=eliminate(join(part,y),i)
    return length(eliminate(join(letter(-2,2),y),0))


def packets(rng,ct,limit=1000):
    for j in range(limit):
        m=rng.randint(1,8)
        d=tuple((rng.randrange(i),rng.randrange(2)) for i in range(1,m+1))
        d=d+((1,rng.randrange(2)),)
        if not any(g for f,g in d):
            continue
        w=letter(-1,2)
        gamma=()
        for k in range(rng.randrange(7)):
            if rng.randrange(2):
                w=repeat(w,rng.choice([ONE,parse('00 10'),parse('00 11')]))
                gamma=log_head(length(w))
            else:
                w=join(w,repeat(letter(-2,2),rng.choice([(),ONE,parse('00 10'),parse('00 11')])))
        a=expanded_packet(d,w)
        b=charge(d,log_head(length(w)),log_head(w.counts[-1]),gamma)
        assert log_head(a)==b,(d,w,a,b)
        ct['packet']+=1


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser()
    cli.add_argument('--max',type=int,default=6)
    cli.add_argument('--random',type=int,default=2000)
    a=cli.parse_args()
    d=Counter()
    for n in range(1,a.max+1):
        for p in cases(n):
            check(p,d)
        print(n,d,flush=True)
    rng=Random(35193)
    packets(rng,d)
    for _ in range(a.random):
        n=rng.randint(5,13)
        p=tuple((rng.randrange(i),int(i>1 and rng.randrange(4)==0)) for i in range(1,n+1))
        check(p,d)
    print('OK',d)
