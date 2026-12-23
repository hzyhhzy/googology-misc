"""Project an active branch even if the original ancestor has high incoming edges."""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, covers, control, depths, expand, lower, natural
from ordinary_copies import relative
from ordinary_gap import erase_gap
from ordinary_heads import head
from ordinary_order import ends, first_violation
from ordinary_promote import Transfer, project, insert


def unroll(p: Row):
    """Write out the first copy, retaining the shifted original instruction."""
    if not p:
        return None
    m=control(p[-1])
    if not m:
        return None
    a=p[-1][m-1]
    return expand(p,1)+relative(p[-1:],a,len(p))


class Projection(NamedTuple):
    transfer:Transfer
    mode:str
    before:Row
    result:Row

    def verify(self,p: Row,k=2):
        w,mode,z,q=self
        a,v,d,e,u,block,r=w
        assert w.check(p,k=k,shielded=True)
        assert z[:e]==p[:a]+u
        base=insert(p,a,u)
        if mode=='high':
            assert erase_gap(z,a,e+1)==base
        else:
            proof=head(z,a,e+1)
            assert proof and proof.result==base and proof.verify(z,k)
        assert not any(a in c[d+1:] or any(a<y<=e for y in c) for c in z[e:])
        assert q==p[:a]+block+relative(z[e:],e+1,a+len(block)+1)
        assert natural(depths(q))==q
        if mode=='return':
            gap=len(p)-a
            wq=len(q)-a
            assert control(p[-1])<=d+1 and p[-1][control(p[-1])-1]==a
            im=tuple(range(1,a))+tuple(a+t*wq+len(block)+1+i
                                      for t in range(k+1) for i in range(gap))
            assert covers(expand(p,k),expand(q,k),im)
        else:
            assert covers(p,q,tuple(range(1,a))+tuple(range(a+len(block)+1,len(q)+1)))
        return True


def projections(p: Row):
    issue=first_violation(p,check=False)
    if not issue:
        return
    d,a,v=issue
    if d<1 or p[a-1][d+1:]!=p[v-1][d+1:]:
        return
    last=ends(p)
    if last[a+1]<v or not any(a in c[d+1:] for c in p[a:]):
        return
    seen=set()
    g=(a,)*(d+1)+p[a-1][d+1:]
    for e in range(last[v],v,-1):
        if e<last[a+1]:
            u=p[:e]
        else:
            u=lower(p[:e])
            if len(u)<e or u[-1][0]<=a:
                continue
        z=u+(g,)+relative(p[a:],a,e+1)
        def options(z):
            if natural(depths(z))==z:
                if erase_gap(z,a,e+1):
                    yield 'high',z
                elif head(z,a,e+1):
                    yield 'head',z
            m=control(p[-1])
            if m and m<=d+1 and p[-1][m-1]==a:
                alt=z[:-1]+(z[-1][:m-1]+p[-1][m-1:],)
                if natural(depths(alt))==alt and head(alt,a,e+1):
                    yield 'return',alt
        for mode,aux in options(z):
            for block,r in project(u,a,v,d):
                key=(block,mode=='return')
                if key in seen:
                    continue
                seen.add(key)
                w=Transfer(a,v,d,e,u[a:],block,r)
                q=p[:a]+block+relative(aux[e:],e+1,a+len(block)+1)
                if q>p and natural(depths(q))==q:
                    yield Projection(w,mode,aux,q)

class Weaker(NamedTuple):
    a:int
    stop:int
    result:Row
    witness:Transfer

    def verify(self,p: Row,k=2):
        a,j,q,z=self
        assert z.check(q,k=k)
        assert z.apply(q)==p
        assert covers(q,p,tuple(range(1,a+1))+tuple(range(j+1,len(p)+1)))
        return True


def weaker(p: Row):
    """The later live subtree supplies the old block by projection."""
    from interior import splice
    from parents import chain
    if len(p)<4:
        return
    last=ends(p)
    for a in range(1,len(p)-2):
        j=last[a+1]
        if not a+1<=j<=len(p)-2 or p[j][0]!=a:
            continue
        # Erase zero or more additional complete children only with a witness.
        while j<=len(p)-2 and p[j][0]==a:
            top=last[j+1]
            width=j-a
            if top-j>width:
                q=splice(p,a+1,j,())
                degree=max((i for c in q[a:] for i,y in enumerate(c,1) if y==a),default=0)
                for v in range(a+1,top-2*width+1):
                    e=v+width
                    d=sum(a in chain(q,v,i) for i in range(len(p[0])))
                    if d<max(1,degree-1) or q[a-1][d:]!=q[v-1][d:]:
                        continue
                    u=q[:e] if e<top-width else lower(q[:e])
                    if len(u)<e or u[-1][0]<=a:
                        continue
                    im=tuple(range(1,a))+tuple(range(v,e+1))
                    if not covers(p[:j],u,im):
                        continue
                    z=Transfer(a,v,d,e,u[a:],p[a:j],0)
                    yield Weaker(a,j,q,z)
                    break
            j=top

class Roll(NamedTuple):
    a:int
    stop:int
    result:Row

    def verify(self,p: Row,k=2):
        a,e,q=self
        d=len(p)-len(q)
        v=e-d
        assert unroll(q[:v])==p[:e]
        assert expand(q[:v],k+1)==expand(p[:e],k)
        if e<len(p):
            m=control(p[-1])
            cut=p[-1][m-1] if m else len(p)
            x=expand(q,k)
            for t in (range(k,-1,-1) if cut<=a else [0]):
                shift=t*(len(q)-cut)
                x=unroll(x[:v+shift])+relative(x[v+shift:],v+shift+1,e+shift+1)
            assert x==expand(p,k)
        return True


def rolls(p: Row):
    for e in range(len(p),2,-1):
        m=control(p[e-1])
        if not m:continue
        v=p[e-1][m-1]
        a=2*v-e
        if not 1<=a<v:continue
        if any(a<y<=e or y==a and j>m
               for col in p[e:] for j,y in enumerate(col,1)):
            continue
        u=p[:v-1]+relative(p[e-1:e],v,a)
        if unroll(u)!=p[:e]:
            continue
        q=u+relative(p[e:],e+1,v+1)
        if natural(depths(q))==q:
            yield Roll(a,e,q)

class Crowd(NamedTuple):
    a:int
    stop:int
    result:Row
    project:Transfer

    def verify(self,p: Row,k=2):
        from ordinary_siblings import reaches
        a,stop,q,w=self
        assert w.check(q,k=k)
        right=w.apply(q)
        at=a+1
        last=ends(p)
        assert last[stop+1]>stop+1
        while at<=stop:
            x=last[at]
            h=p[:a]+relative(p[at-1:x],at,a+1)
            assert reaches(right[:ends(right)[a+1]],h,verify=True)
            at=x+1
        assert at==stop+1
        plus=p[:stop]+relative(right[a:],a+1,stop+1)
        assert covers(p,plus,tuple(range(1,stop+1))+tuple(range(stop+len(w.block)+1,len(plus)+1)))
        assert covers(q,p,tuple(range(1,a+1))+tuple(range(stop+1,len(p)+1)))
        return True


def crowds(p: Row):
    """A single projected tree absorbs any number of preceding siblings."""
    from ordinary_siblings import reaches
    from ordinary_order import violations
    from ordinary_promote import transfers
    from interior import splice
    n=len(p)
    if n<5:return
    last=ends(p)
    for a in range(1,n-3):
        at=a+1
        before=[]
        while at<n and p[at-1][0]==a:
            j=last[at]
            if j>=n-1 or p[j][0]!=a:break
            before.append(p[:a]+relative(p[at-1:j],at,a+1))
            at=j+1
            if last[at]==at:continue
            q=splice(p,a+1,j,())
            for issue in violations(q,check=False):
                if issue.earlier!=a or not issue.row:continue
                for w in transfers(q,issue=issue):
                    r=w.apply(q)
                    top=r[:ends(r)[a+1]]
                    if any(not reaches(top,t) for t in before):continue
                    yield Crowd(a,j,q,w)
                    break
