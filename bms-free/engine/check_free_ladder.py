from collections import Counter
from itertools import product
from free_bms import tables,expand,compact_rows,parse,fmt
from free_ladder import units,value,limit,low_chain,reset,absorb
from check_free_split import answer
from free_solver import pad
from free_fill import lower
from arithmetic import log_head,times,plus
from parents import diagonal


def check(p,d):
    h=len(p[0])
    def agrees(n,k):
        d[k]+=1
        v=answer(p)
        if v:
            assert v==n,(p,k,n,v)
            d['agree']+=1
    if v:=value(p):
        agrees(v,'finite')
    if v:=limit(p):
        agrees(v,'period')
        count=0
        for k in range(1,7):
            z=units(compact_rows(expand(p,k)))
            assert z and z[1]>=count and (k<2 or z[1]>count),(p,k,z)
            count=z[1]
    if q:=low_chain(p):
        if t:=answer(q):
            agrees(pad(t,h),'chain')
        for k in range(4):
            a=compact_rows(expand(p,2+k))
            for i in range(len(a),len(p),-1):
                a=lower(a,i)
            assert a==expand(q,k)
            d['lower']+=1
    if v:=reset(p):
        agrees(v,'reset')
        e=pad(diagonal(2,2),h)
        x=e
        for j in range(4):
            q=expand(p,j)
            if t:=answer(q):
                assert t==x,(p,j,t,x)
                d['reset-terms']+=1
            x=plus(x,times(e,e))
    for i,q in absorb(p):
        if (v:=answer(q)) and log_head(v)==v:
            agrees(v,'absorb')


if __name__=='__main__':
    d=Counter()
    for h,n in [(2,5),(3,4),(4,3),(5,3)]:
        for p in tables(h,n):
            check(p,d)
        print(h,n,d,flush=True)
    for start in ('00 11','00 10 00 11','00 00 11 11'):
        for choices in product(range(3),repeat=4):
            p=parse(start)
            u=units(p)[0]
            if p[-1][1]!=u:
                p+=((u,u),)
            for i in choices:
                p+=((0,u if i==0 else len(p)),)
                u=len(p)
                p+=(((0,0),(u,0),(u,u))[i],(u,u))
            z=value(p)
            assert z
            # Compare one step of the independent interval elimination.
            from free_box import Box
            j=len(parse(start))
            t=p[j][1]
            if t!=1:
                p=Box(p,j,j).result()
            p=Box(p,1,j).result()
            # The private low letters become zeros when releasing the new prefix.
            k=j+2 if t!=1 else j+1
            q=tuple(tuple(x-k if x>k else 0 for x in c) for c in p[k:])
            assert value(q)==z,(p,z,q)
            d['box']+=1
    print('OK',d)
