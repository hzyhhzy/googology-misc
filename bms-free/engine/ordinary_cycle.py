"""Deleting a whole interval in every copy of an outer return.

The upper certificate transports a fixed descent to a later copy, and
recovers the omitted interval by expanding one extra column there.
Parent addresses are absolute, columns are numbered from one.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, chain, control, covers, depths, expand, lower, natural
from ordinary_copies import relative
from ordinary_order import ends
from ordinary_repeat import add_before
from ordinary_siblings import reaches


def move(block: Row,old: int,new: int,after: int):
    return tuple(tuple(new if y==old else y+after-old if y>old else y for y in c)
                 for c in block)


class Cycle(NamedTuple):
    a:int
    v:int
    start:int
    d:int
    gate:Row
    result:Row

    def verify(self,p: Row,k=2):
        a,v,b,d,g,q=self
        wp=len(p)-a
        wq=len(q)-a
        r=0 if q[:-1]==g or reaches(q[:-1],g) else len(g)
        probe=expand(q,r)
        assert probe==g or reaches(probe,g,verify=True)
        assert covers(q[:-1],p[:-1],tuple(range(1,a))+(v,)+tuple(range(b,len(p))))
        # At each seam, the image of the new a is again the next v.
        im=list(range(1,a))
        for t in range(k+1):
            im.append(v+wp*t)
            im.extend(range(b+wp*t,len(p)+wp*t))
        assert covers(expand(q,k),expand(p,k),tuple(im))

        if b>v+1:
            h=lower(g)
            assert reaches(h+relative(q[a:-1],a,len(h)),
                           h+relative(p[v:b-1],v,len(h)),verify=True)
        # z after i replacements is P up to a_i followed by Q-periods.
        z=expand(q,2*k+max(r,1))
        target=expand(p,k)
        for i in range(k+1):
            u=a+i*wp
            assert z[:u]==target[:u]
            assert covers(p[:a],z[:u],tuple(range(1,a))+(u,))
            assert z[u:u+wq-1]==relative(q[a:-1],a,u)
            e=len(z)-wq
            assert z[e][0]>u and u+1 in chain(z,e+1,0)
            doubled=add_before(z,u+1,e)
            # Keep the first subtree prefix. Transport Q^- -> G on the next.
            moved=z[:e]+move(g[a:],a,u,e)
            assert doubled[e:e+len(probe)-a]==move(probe[a:],a,u,e)
            assert covers(probe,doubled,tuple(range(1,a))+(u,)+tuple(range(e+1,e+len(probe)-a+1)))
            ext=expand(moved,1)[:len(moved)+e-u]
            # Skip the first, unshifted subtree. What remains starts with
            # the lowered gate followed by the shifted subtree.
            base=z[:u]+relative(lower(g)[a:],a,u)
            t=len(base)
            short=base+relative(z[u:e],u,t)
            assert covers(short,ext,tuple(range(1,u+1))+tuple(range(e+1,len(ext)+1)))
            if b>v+1:
                aux=base+move(p[v:b-1],a,u,t-1)+move(z[u:e],u,t,t+b-v-1)
            else:
                aux=short
            nxt=target[:u+b-a-1]+move(z[u:e],u,u+v-a,u+b-a-1)
            positions=tuple(range(1,u+1))+(tuple(range(t,len(aux)+1)) if b>v+1
                                              else tuple(range(u+1,len(aux)+1)))
            assert covers(nxt,aux,positions)
            z=nxt
        assert z[:len(target)]==target
        return True


def cycles(p: Row):
    n=len(p)
    if n<4:
        return
    h=len(p[0])
    x=p[-1]
    m=control(x)
    if m<2:
        return
    a=x[m-1]
    last=ends(p)
    for v in chain(p,n,0):
        if v<=a:
            break
        if v>=n-1:
            continue
        b=next(i for i in range(v+1,n+1) if last[i]>=n)
        if b==n or p[b-1][0]!=v:
            continue
        if any(a<=y<v for c in p[b-1:-1] for y in c):
            continue
        if min(x[:m-1])<v or any(v<y<b for y in x[:m-1]):
            continue
        if b>v+1 and (v!=a+1 or last[v+1]!=b-1):
            continue
        def to_a(y):
            return a if y==v else y-(b-1-a) if y>=b else y
        q=p[:a]+tuple(tuple(map(to_a,c)) for c in p[b-1:])
        if natural(depths(q))!=q:
            continue
        for d in range(m-1,h):
            if a not in chain(p,v,d-1) or p[a-1][d:]!=p[v-1][d:]:
                continue
            if b==v+1:
                g=p[:v-1]+(p[v-1][:d]+(a,)+(0,)*(h-d-1),)
            else:
                if p[v-1][:d]!=(a,)*d:
                    continue
                high=(a,)*(d+1)+p[a-1][d+1:]
                g=p[:a]+(high,(a+1,)*d+(a,)+(0,)*(h-d-1))
                base=lower(g)
                if not reaches(base+relative(q[a:-1],a,a+2),
                               base+relative(p[v:b-1],v,a+2)):
                    continue
            if reaches(q,g):
                yield Cycle(a,v,b,d,g,q)
