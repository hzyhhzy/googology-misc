"""Check the sandwich of every optional-edge pattern and the interval form."""
from itertools import product
from free_bms import expand,turn,marked,control
from free_alternating import *
from free_solver import marked_nf
from free_local import solve as local
from free_visible import solve as scan
from free_endpoint import project
from check_free_split import links


def model(k):
    q=[(0,0),(0,0)]
    pairs=[(1,2)]
    root=3
    for j in range(k+1):
        q.append((0,0))
        for i,(d,e) in enumerate(pairs):
            if i:q.append((d,0))
            q.append((e,e))
            if i<j or j<k:q.append((root,root))
        if j<k:
            pairs.append((len(q)+1,len(q)+2))
            q.extend([(0,0),(0,0)])
            root=len(q)+1
    return tuple(q)


def run():
    z=parse('00 11 21')
    w=z
    count=0
    for k in range(11):
        p=ceiling(2*k+3)
        a=tuple((0,g,h) for f,g,h in p)
        assert compact_rows(a)==w
        assert marked(w)
        assert scan(w)==z
        if k<3:assert marked_nf(w)==z
        w=turn(w)
        for t in product((0,1),repeat=k+1):
            b=tuple((f*t[(i-3)//2] if f else 0,g,h)
                    for i,(f,g,h) in enumerate(p,1))
            assert solve(b)==parse('000 110 210')
            image=list(range(len(b)+1))
            links(a,b,image)
            links(b,p,image)
            count+=1
    r=ceiling(3)
    for j in range(30):
        q=expand(r,j)
        t=ceiling_term(q)
        assert simple(t) and marked(t)
        assert model(j)==t,(j,model(j),t)
        if j<=13:
            a=local(t).rank
            assert a<z
            if j<=7:assert a==scan(t)
            if j<=4:assert a==marked_nf(t)
    print('OK',count,'patterns, 30 terms')


if __name__=='__main__':run()
