"""Use the first new seam to bound incoming rows of a projection."""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, chain, control, covers, depths, expand, lower, natural
from ordinary_copies import relative
from ordinary_order import ends
from ordinary_repeat import repeat
import ordinary_promote as pp


class Shield(NamedTuple):
    transfer:pp.Transfer
    result:Row

    def verify(self,p: Row,k=2):
        t,q=self
        a,v,d,e,u,block,r=t
        n=len(p)
        assert a in chain(p,v,d-1) and p[v-1][d:]==p[a-1][d:]
        assert covers(p,q,tuple(range(1,a))+tuple(range(a+len(block)+1,len(q)+1)))
        # Obtain the selected long prefix followed by V and Q's remaining copies.
        big=expand(p,k+1)
        shift=0
        if e==n:
            root=next(i for i in chain(big,n,0) if big[i-1][0]==a)
            big=repeat(big,root,n)
            shift=n-root+1
        small=expand(q,k)
        tail=relative(small[a+len(block):],a+len(block)+1,e+1)
        lhs=p[:a]+u
        pos=tuple(range(1,e+1))+tuple(range(n+shift,len(big)+1))
        assert covers(lhs+tail,big,pos)
        assert not any(a<y<=e or y==a and i>d+1
                       for c in tail for i,y in enumerate(c,1))
        # Projection, in the ordinary or common-final-control case.
        rhs=q[:a+len(block)]
        if not r:
            assert covers(rhs,lhs,tuple(range(1,a))+tuple(range(v,e+1)))
        else:
            low=lhs[:-1]+(lhs[-1][:r-1]+(a,)+(0,)*(len(p[0])-r),)
            assert covers(low,lhs,tuple(range(1,e+1)))
            im=tuple(range(1,a))+tuple(i+j*(e-a) for j in range(k+1)
                                         for i in range(v,e))
            assert covers(expand(rhs,k),expand(low,k),im)
        return True


def shields(p: Row):
    n=len(p)
    x=p[-1];m=control(x)
    if m<3:return
    a=x[m-1]
    for d in range(m-2,0,-1):
        V=(a,)*(d+1)+p[a-1][d+1:]
        for v in range(a+1,n-1):
            if a not in chain(p,v,d-1) or p[a-1][d:]!=p[v-1][d:]:continue
            for e in range(n,v,-1):
                if e==n:
                    if x[0]<=a:continue
                    t=lower(p)
                    if v not in chain(t,n,0):continue
                else:t=p[:e]
                for block,r in pp.project(t,a,v,d):
                    step=pp.Transfer(a,v,d,e,t[a:],block,r)
                    q=p[:a]+block+(V,)+relative(p[a:],a,a+len(block)+1)
                    if q<=p or natural(depths(q))!=q:continue
                    yield Shield(step,q)
