"""Check unrestricted epsilon iteration against marked programs and inverse steps."""
from __future__ import annotations
from collections import Counter
from arithmetic import head, kernel, plus, times_power, next_epsilon
from free_epsilon import index, program, iterate, ceiling_step, mixed
from marked_fast import solve
from parents import diagonal, tables, standard, parse


def check(h,n):
    data=[p for j in range(1,n+1) for p in tables(h,j) if standard(p)]
    one=diagonal(h,1)
    eps=diagonal(h,2)
    count=Counter()
    for a in data:
        if kernel(head(a))==a:
            assert iterate(one,index(a))==a
            count['inverse']+=1
        assert iterate(a,())==a and iterate(a,one)==next_epsilon(a)
        assert iterate(one,ceiling_step(one,a))>=a
        for e in data:
            v=iterate(a,e)
            assert standard(v) and a<v and e<=v and kernel(head(v))==v,(a,e,v)
            count['forward']+=1
            q=program(kernel(head(a)),e,keep_roots=True)
            assert solve(q).answer==v,(a,e,q,v)
            for b in (one,eps):
                assert iterate(a,plus(e,b))==iterate(v,b),(a,e,b)
                count['sum']+=1
    return count


def limits():
    x=parse('00')
    w=parse('00 10')
    e0=parse('00 11')
    ew=parse('00 11 20')
    f=iterate(ew,w)
    assert mixed(x,(),w)==ew and mixed(x,e0,w)==ew
    assert mixed(x,ew,w)==ew and mixed(x,f,w)==f
    d=times_power(f,x)
    assert mixed(x,d,w)==iterate(d,w)>d
    assert mixed(x,next_epsilon(f),w)==iterate(f,w)
    assert index(parse('00 11 20 33'))==e0


if __name__=='__main__':
    limits()
    print('OK',check(2,4)+check(3,3))
