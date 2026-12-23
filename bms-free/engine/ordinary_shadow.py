"""Lift a repeated branch whose initial point is a lowered copy of an ancestor.

The earlier prefix with one gate must be reachable from the proposed table.
See ordinary-shadow.zh-CN.md. Operates on absolute parent addresses.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, chain, expand, lower, covers, natural, depths
from ordinary_repeat import add_before
from ordinary_order import ends
from ordinary_siblings import reaches
import interior


class Shadow(NamedTuple):
    a:int
    v:int
    d:int
    gate:Row
    result:Row

    def check(self,p: Row,k=2):
        a,v,d,g,q=self
        assert covers(q,p,tuple(range(1,a))+tuple(range(v,len(p)+1)))
        assert lower(g)==p[:v]
        assert reaches(q,g,verify=True)
        # Take an approximation reaching g. Use a larger one if necessary.
        l=max(k,len(g),1)
        # The comparison is proved by transporting a path, not just by lex.
        assert g==expand(q,l) or reaches(expand(q,l),g,verify=True)
        z=expand(q,l)
        y=expand(p,l)
        m=control(p[-1])
        if p[-1][m-1]<a:
            return self.outside(p,k,l)
        if p[-1][m-1]==v and m>d+1:
            # Put the old prefix in a spare copy. The new gate can
            # reach the initial a along row d+1, through all the seams.
            from ordinary_copies import relative
            x=expand(q,k)
            big=expand(q,k+1+l)
            w=len(x)+1
            assert big[w:]==relative(z[a:],a,w)
            assert covers(q[:a],big[:w],tuple(range(1,a))+(w,))
            high=big[:w]+relative(g[a:],a,w)
            assert covers(g,high,tuple(range(1,a))+tuple(range(w,len(high)+1)))
            low=high[:-1]+(high[-1][:d]+(a,)+high[-1][d+1:],)
            assert covers(low,high,range(1,len(high)+1))
            top=expand(low,1,limit=len(low)+len(x)-a)
            im=tuple(range(1,a))+tuple(range(w,len(top)+1))
            assert covers(expand(p,k),top,im)
            return True
        if control(q[-1])==1 and q[-1][0]==a+1:
            u=expand(q,2*l+1)
        else:
            u=add_before(expand(q,l+1),a+1,len(z))
        # Replace the later subtree by the shorter prefix with its gate.
        upper=insert(z,g,a)
        ext=interior.descend(upper,len(upper),1)
        new=insert(z,y,a)
        assert ext[:len(new)]==new
        assert covers(y,new,tuple(range(1,a+1))+tuple(range(len(z)+1,len(new)+1)))
        assert u[:2*len(z)-a]==insert(z,z,a)
        return True

    def outside(self,p: Row,k:int,l:int):
        """Restore one hidden interval per copy of the external cut."""
        from ordinary_copies import relative
        from ordinary_repeat import repeat
        a,v,d,g,q=self
        u=p[-1][control(p[-1])-1]
        period=len(p)-u
        target=expand(p,k)
        current=expand(q,2*k+1+l)
        for t in range(k+1):
            sh=t*period
            n=2*(k-t)+l
            i=a+sh
            first=target[:i]
            at=tuple(range(1,u))+tuple(range(u,i+1))[-(a-u+1):]
            assert covers(q[:a],first,at)
            term=first+relative(q[a:],u,u+sh)
            assert current==expand(term,n+1)
            x=expand(term,n)
            bg=repeat(current,i+1,len(x))
            goal=first+relative(g[a:],u,u+sh)
            lifted=insert(x,goal,i)
            f=expand(q,l)
            assert covers(f,bg,at+tuple(range(len(x)+1,len(x)+len(f)-a+1)))
            assert lower(goal)==target[:v+sh]
            top=expand(lifted,1,limit=len(lifted)+len(x)-i)
            # Forget the spare subtree used for the transport.
            current=first+relative(top[len(x):],len(x)+1,i+1)
            im=tuple(range(1,i+1))+tuple(range(len(x)+1,len(top)+1))
            assert covers(current,top,im)
            assert current[:v+sh]==target[:v+sh]
        assert current[:len(target)]==target
        return True


def insert(z: Row,b: Row,a: int):
    """Insert z[a:] after a in b, leaving any pointer to a unchanged."""
    t=len(z)-a
    return z+tuple(tuple(y+t if y>a else y for y in c) for c in b[a:])


def shadow(p: Row,a: int,v: int,d: int):
    if not 1<=a<v<len(p) or not d or d>=len(p[0]):
        return None
    if a not in chain(p,v,d-1) or p[a-1][d:]!=p[v-1][d:]:
        return None
    m=control(p[-1])
    if not m:
        return None
    cut=p[-1][m-1]
    if a<=cut<v or cut==v and m<=d or cut<a and m<2:
        return None
    if any(a<=y<v for c in p[v:] for y in c):
        return None
    if (cut!=v or m<=d+1) and (p[v][0]!=v or ends(p)[v+1]!=len(p)):
        return None
    q=p[:a]+tuple(tuple(y-(v-a) if y>=v else y for y in c) for c in p[v:])
    if natural(depths(q))!=q:
        return None
    g=p[:v-1]+(p[v-1][:d]+(a,)+(0,)*(len(p[0])-d-1),)
    if not reaches(q,g):
        return None
    return Shadow(a,v,d,g,q)


def shadows(p: Row):
    h=len(p[0])
    if h<2 or len(p)<3:
        return
    for v in chain(p,len(p),0):
        for d in range(1,h):
            for a in chain(p,v,d-1):
                z=shadow(p,a,v,d)
                if z:
                    yield z

class Context(NamedTuple):
    part:Shadow
    end:int
    result:Row

    def check(self,p: Row,k=2):
        from ordinary_copies import relative
        w,e,q=self
        assert w.check(p[:e],k)
        a,v,d,gate,z=w
        assert q==z+relative(p[e:],e+1,len(z)+1)
        assert not any(a<y<=e or y==a and i>d+1
                       for col in p[e:] for i,y in enumerate(col,1))
        m=control(p[-1])
        if not m:return True
        cut=p[-1][m-1]
        u=expand(p,k)
        for t in (range(k,-1,-1) if cut<=a else [0]):
            shift=t*(len(p)-cut)
            at=e+shift
            before=u[:a+shift]
            suffix=relative(z[a:],max(a,cut),max(a,cut)+shift)
            if cut<a and shift:
                suffix=relative(z[a:],cut,cut+shift)
            # The transport uses the original path with a covered prefix.
            pos=tuple(range(1,min(a+1,cut)))+tuple(range(min(a+1,cut)+shift,a+shift+1))
            assert covers(p[:a],before,pos)
            assert before[-1][d:]==tuple(pos[y-1] if y else 0 for y in p[a-1][d:])
            assert u[a+shift:at]==relative(p[a:e],cut,cut+shift)
            u=before+suffix+relative(u[at:],at+1,at+1+a-v)
        assert u==expand(q,k)
        return True


def contexts(p: Row):
    from ordinary_copies import relative
    from ordinary_order import violations
    for end in range(len(p)-1,2,-1):
        if p[end][0]>=end-1:
            continue
        u=p[:end]
        for d,a,v in violations(u,check=False):
            if not d or v>=end:continue
            if any(a<y<=end or y==a and i>d+1
                   for col in p[end:] for i,y in enumerate(col,1)):
                continue
            w=shadow(u,a,v,d)
            if not w:
                continue
            q=w.result+relative(p[end:],end+1,len(w.result)+1)
            if natural(depths(q))==q:
                yield Context(w,end,q)
