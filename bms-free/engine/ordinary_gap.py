"""A low column followed by a taller return and another high branch.

The old address has two images.  A high use is sent to the later one;
an independent continuation can still use the earlier one in low rows.
See ordinary-gap.zh-CN.md.  Absolute parent pointers throughout.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, chain, expand, covers, natural, depths, validate
from ordinary_siblings import reaches
from surgery import split_at
import flex


def erase_gap(p: Row,a: int,b: int):
    """One-sided comparison p <= q. No later edge into [a,b)."""
    if not 1<=a<b<len(p):
        return None
    t=p[b-1].count(a)
    if not t or p[b-1][:t]!=(a,)*t or p[b-1][t:]!=p[a-1][t:]:
        return None
    last=None
    for col in p[b:]:
        if any(a<=y<b for y in col):
            return None
        if b in col:
            last=col
    if last is None or b not in last[t:]:
        return None
    q=p[:b-1]+tuple(tuple(a if y==b else y-int(y>b) for y in c) for c in p[b:])
    validate(q)
    return q


def check_erasure(p: Row,a: int,b: int,k: int):
    """Reconstruct the terminal comparison with an unused final copy."""
    q=erase_gap(p,a,b)
    assert q and b in p[-1]
    v=p[-1][control(p[-1])-1]
    if v==b:
        n=len(q)-a
        im=tuple(range(1,b))+tuple(a+n*(j+1)+w for j in range(k+1)
                                 for w in [0]+list(range(b-a,n)))
        assert covers(expand(p,k),expand(q,k+1),im)
    else:
        assert v<a
        t=expand(p,k+1)
        pos=b+(k+1)*(len(p)-v)
        anc=a+(k+1)*(len(p)-v)
        # Spare copy uses the shorter pattern in its body and retains the seam.
        t=t[:pos-1]+tuple(tuple(anc if y==pos else y-int(y>pos) for y in c) for c in t[pos:])
        for j in range(k,-1,-1):
            sh=j*(len(p)-v)
            assert t[:len(expand(p,j))]==expand(p,j)
            t=erase_gap(t,a+sh,b+sh)
            assert t
        assert t==expand(q,k+1)
    return True


class Fork(NamedTuple):
    a:int
    t:int
    stop:int
    result:Row
    cut:bool
    def verify(self,p: Row,k=2):
        a,t,e,q,cut=self
        d=control(p[a-1])
        v=split_at(q,a,t-1,retain=d)
        assert v
        b=a+2
        if cut:
            assert flex.witness(p,q) and e==len(p)
            z=expand(v,k)
            for j in range(k,-1,-1):
                offset=j*(len(v)-a)
                z=erase_gap(z,a+offset,b+offset)
                assert z
            assert z==expand(p,k)
        else:
            assert erase_gap(v[:e+1],a,b)==p[:e]
            # The inserted column to be absorbed by the first high child.
            c=(a+1,)*(t-1)+p[a][t-1:]
            assert reaches(q[:a+2],q[:a+1]+(c,),verify=True)
            tmp=q[:a+1]+(c,)+tuple(tuple(y+int(y>a+1) for y in x)
                                     for x in q[a+1:e])
            assert covers(p[:e],tmp,tuple(range(1,a))+tuple(range(a+1,e+2)))
        return True


def fork(p: Row,a: int):
    if not 1<a<=len(p)-2:
        return
    b,c=p[a-1:a+1]
    d=control(b)
    t=c.count(a)+1
    if not 2<=t<=d<control(c) or c[t-1:d]!=b[t-1:d]:
        return
    if c[:t-1]!=(a,)*(t-1) or any(a+1 in x for x in p[a+1:]):
        return
    if p[a+1][:t+1]!=(a,)*(t+1):
        return
    high=b[:t-1]+c[t-1:]
    mid=(a,)*t+b[t:]
    stem=p[:a-1]+(high,mid)
    last=max(i for i,x in enumerate(p,1) if a in x[t:])
    def inside(e):
        return stem+tuple(tuple(a+1 if y==a else y for y in x) for x in p[a+1:e])
    # Standard case. The continuation sees only a in the first t rows.
    for e in range(last,len(p)+1):
        if any(a in x for x in p[last:e]):
            break
        if any(a<y<=e for x in p[e:] for y in x):
            continue
        z=inside(e)
        q=z+p[e:]
        if natural(depths(q))==q and split_at(q,a,t-1,retain=d):
            yield Fork(a,t,e,q,False)
        break
    # The final control may land on a while also referencing an inner column.
    if (last<len(p) and not any(a in x for x in p[last:-1])
            and control(p[-1])<=t and p[-1].count(a)==1 and p[-1][control(p[-1])-1]==a
            and len(p)<=10):
        q=inside(len(p)-1)+p[-1:]
        if (natural(depths(q))==q and split_at(q,a,t-1,retain=d)
                and flex.witness(p,q,nodes=2500)):
            yield Fork(a,t,len(p),q,True)


def forks(p: Row,*,verify=False):
    for a in range(2,len(p)-1):
        for z in fork(p,a):
            if verify:
                assert z.verify(p)
            yield z

class InitialWindow(NamedTuple):
    part:InitialCopy
    end:int
    mode:str
    result:Row

    def verify(self,p: Row,k=2):
        from ordinary_copies import relative
        w,end,mode,q=self
        a,s,r,d,_,e=w
        assert w.verify(p[:end],k)
        m=control(p[-1])
        cut=p[-1][m-1] if m else len(p)
        z=expand(p,k)
        for i in (range(k,-1,-1) if cut<=a else [0]):
            shift=i*(len(p)-cut)
            stop=end+shift
            b=a+shift
            if mode=='open':
                stop=max(j for j,c in enumerate(z,1) if b in c)
            v=next(y for y in initial_copies(z[:stop],source=e+shift)
                   if y.a==b and y.e==r and y.at==e+shift
                   and y.result[b].count(b)==q[a].count(a))
            assert v.verify(z[:stop],k)
            if mode=='open':
                z=v.result+relative(z[stop:],b,b+1)
            else:
                assert not any(b<y<=stop or y==b and row>min(r,q[a].count(a))+1
                               for c in z[stop:] for row,y in enumerate(c,1))
                z=v.result+relative(z[stop:],stop+1,stop+2)
        assert z==expand(q,k)
        return True


def initial_windows(p: Row):
    """Extend the initial-copy comparisons to a low or still active tail."""
    from ordinary_copies import relative
    if len(p)<5:return
    for end in range(len(p)-1,3,-1):
        m=control(p[end-1])
        if not m:continue
        a=p[end-1][m-1]
        if a<2 or a>=end-1:continue
        open_tail=not any(a in c for c in p[end:])
        if not open_tail and any(a<y<=end for c in p[end:] for y in c):
            continue
        for w in initial_copies(p[:end]):
            if open_tail:
                q=w.result+relative(p[end:],a,a+1)
                mode='open'
            else:
                if any(a in c[min(w.e,w.result[a].count(a))+1:] for c in p[end:]):
                    continue
                q=w.result+relative(p[end:],end+1,end+2)
                mode='closed'
            if natural(depths(q))==q:
                yield InitialWindow(w,end,mode,q)

class SeamSplit(NamedTuple):
    b:int
    r:int
    d:int
    e:int
    t:int
    split:Row
    proof:object
    result:Row

    def verify(self,p: Row,k=2):
        b,r,d,e,t,l,z,q=self
        assert split_at(q,b,r,retain=d)==l
        assert covers(p,q,tuple(range(1,b))+tuple(range(b+1,len(q)+1)))
        return z.replay(l,p,k)


def seam_splits(p: Row):
    from ordinary_copies import relative
    import ordinary_pump as pu
    n=len(p)
    m=control(p[-1])
    if m<3:return
    a=p[-1][m-1]
    h=len(p[0])
    for b in range(a+1,n-1):
        low=p[b-1]
        for e in range(b+1,n):
            x=p[e-1]
            r=sum(y>=b for y in x)
            if not 0<r<=control(low) or low[r:]>=x[r:] or b not in chain(p,e,r-1):continue
            H=low[:r]+x[r:]
            d=next(i for i in range(r,h) if low[i]!=x[i])
            for t in range(min(r+1,m-2),0,-1):
                if b not in chain(p,n,t):continue
                V=(b,)*t+low[t:]
                q=p[:b-1]+(H,V)+relative(p[b:],b,b+1)
                if natural(depths(q))!=q:continue
                l=split_at(q,b,r,retain=d)
                if not l:continue
                end=expand(p,1)
                z=end+(tuple(y+n-a for y in p[-1][:t])+(b,)+(0,)*(h-t-1),)
                im=tuple(range(1,b+1))+(e,)+tuple(range(len(z),len(z)+n-b+1))
                proof=pu.Pump(z,im)
                if proof.check(l,p) and covers(p,q,tuple(range(1,b))+tuple(range(b+1,len(q)+1))):
                    yield SeamSplit(b,r,d,e,t,l,proof,q)

class InitialCopy(NamedTuple):
    a:int
    j:int
    e:int
    d:int
    result:Row
    at:int=0

    def verify(self,p: Row,k=2):
        a,j,e,d,q,at=self
        assert covers(p,q,tuple(range(1,a))+tuple(range(a+1,len(q)+1)))
        left=split_at(expand(q,k),a,e,retain=d)
        right=expand(p,k+1)
        assert left and covers(left,right,tuple(range(1,a+1))+(at or len(p)-1,)+tuple(range(len(p),len(right)+1)))
        return True


def initial_copies(p: Row,*,source=None):
    """All candidate higher columns, using a low part of the first new seam."""
    if len(p)<4 or not (s:=control(p[-1])):
        return
    a=p[-1][s-1]
    if not 1<a<len(p)-1:
        return
    v=p[a-1]
    d=control(v)
    rest=tuple(tuple(y+int(y>=a) for y in c) for c in p[a:])
    seen=set()
    for at in (range(len(p)-1,a,-1) if source is None else (source,)):
        x=p[at-1]
        e=sum(y>=a for y in x)
        if not (1<=e<=control(v) and v[e:]<x[e:]):
            continue
        d=next(i for i in range(e,len(v)) if v[i]!=x[i])
        if a not in chain(p,at,e-1):
            continue
        high=v[:e]+x[e:]
        for t in range(min(s-1,e+1),-1,-1):
            m=(a,)*t+v[t:]
            q=p[:a-1]+(high,m)+rest
            if q in seen:
                continue
            if (natural(depths(q))==q and split_at(q,a,e,retain=d)
                    and covers(p,q,tuple(range(1,a))+tuple(range(a+1,len(q)+1)))):
                seen.add(q)
                yield InitialCopy(a,s,e,d,q,at)


def initial_copy(p: Row):
    """Use one extra copy to obtain a higher first anchor before the later copies."""
    if len(p)<4:
        return None
    j=control(p[-1])
    a=p[-1][0]
    if not 1<a<len(p)-1 or p[-1][:j]!=(a,)*j:
        return None
    v=p[a-1]
    d=control(v)
    x=p[-2]
    e=sum(y>=a for y in x)
    if not (1<=e<d<control(x) and j<=e+2 and v[e:d]==x[e:d]):
        return None
    if any(a not in chain(p,len(p)-1,i) for i in range(e)):
        return None
    high=v[:e]+x[e:]
    m=(a,)*(j-1)+v[j-1:]
    q=p[:a-1]+(high,m)+tuple(tuple(y+int(y>=a) for y in c) for c in p[a:])
    if natural(depths(q))==q and split_at(q,a,e,retain=d):
        return InitialCopy(a,j,e,d,q)
    return None

class Across(NamedTuple):
    a:int
    e:int
    first:int
    t:int
    work:Row
    result:Row
    upper:str


def opposite(p: Row,q: Row,a: int,e: int):
    """The reverse bound p <= q, independent of the gap inequality."""
    import ordinary_siblings as sib
    from ordinary_order import ends
    from periodic import witness
    if len(p)<=len(q):
        # Map the old anchor to its lower replacement, skipping a fresh peak.
        im=tuple(range(1,a))+tuple(range(a+1,len(p)+2))
        if flex.cover_at(p,q,im):
            return 'skip'
    # Try to absorb a relocated old child by a larger sibling in q.
    part=tuple(tuple(y+int(y>=a) for y in x) for x in p[a:e])
    if q[a+1][0]==a+1 and ends(p)[a+1]>=e:
        pre=q[:a+1]+part
        if len(pre)>a+1 and natural(depths(pre))==pre:
            hi=pre+tuple(tuple(y+len(part) if y>a+1 else y for y in x) for x in q[a+1:])
            if natural(depths(hi))==hi:
                for er in sib.erase(hi):
                    if er.start==a+2 and er.retained==a+2+len(part) and er.result==q:
                        # The old head maps to the new one. If part overlaps the
                        # retained suffix, keep the later copy of the overlap.
                        f=len(p)+a+1-len(q)
                        im=(tuple(range(1,a))+tuple(range(a+1,f+2))
                            +tuple(range(len(pre)+1,len(hi)+1)))
                        if flex.cover_at(p,hi,im):
                            return 'sibling'
    if control(p[-1]) and (witness(p,q,nodes=2500) or (len(p)<=10 and flex.witness(p,q,nodes=2500))):
        return 'period'
    return None


def across(p: Row,*,grow=True):
    """A non-adjacent rise or a rise with live children on the old branch."""
    from ordinary_repeat import add_before
    from ordinary_bridge import candidate,lift
    for e in range(3,len(p)):
        for a in chain(p,e,0):
            if a==1:
                break
            info=candidate(p,a,e)
            if not info:
                continue
            _,r=info
            t=r+1
            if t>=len(p[0]):
                continue
            # Keep the original child if it is still needed.
            if p[e][0]>a:
                first=e
                while first>a and p[first-1][0]>a:
                    first=p[first-1][0]
                if p[e][0]<first or p[first-1][0]!=a:
                    continue
                w=add_before(p,first,e)
            else:
                first=e+1
                w=p
            if (not grow and first==a+1) or not w[e:]:
                continue
            if any(a<y<=e for c in w[e:] for y in c):
                continue
            last=next((c for c in reversed(w[e:]) if a in c),())
            if a not in last[t:]:
                continue
            v=(a,)*t+p[a-1][t:]
            b=e+1
            z=w[:e]+(v,)+tuple(tuple(b if y==a else y+int(y>e) for y in c) for c in w[e:])
            if natural(depths(z))!=z:
                continue
            proof=lift(z,a,e)
            if not proof:
                continue
            q=proof.result
            assert erase_gap(z,a,b)==w and len(q)<=len(p)+1 and q>p
            up=opposite(p,q,a,e)
            if up:
                yield Across(a,e,first,t,z,q,up)

class Projected(NamedTuple):
    a:int
    end:int
    t:int
    copy:Row
    reduced:Row
    result:Row
    cut:bool

    def verify(self,p: Row,k=2):
        from ordinary_repeat import repeat
        a,e,t,copy,v,q,cut=self
        assert copy==repeat(p,a+1,e)
        d=control(p[a-1])
        z=split_at(q,a,t-1,retain=d)
        assert z
        im=tuple(range(1,a+1))+(e,)+tuple(range(e+1,len(copy)+1))
        assert covers(v,copy,im)
        if cut:
            assert flex.witness(p,q)
            u=expand(z,k)
            for j in range(k,-1,-1):
                sh=j*(len(z)-a)
                u=erase_gap(u,a+sh,a+2+sh)
                assert u
            assert u==expand(v,k)
        else:
            assert erase_gap(z,a,a+2)==v
            assert covers(p,q,tuple(range(1,a))+tuple(range(a+1,len(q)+1)))
        return True


def projections(p: Row,*,verify=False):
    """From a live child prefix obtain just one high leaf for a split."""
    from ordinary_repeat import add_before
    n=len(p)
    for a in range(2,n-1):
        b=p[a-1]
        d=control(b)
        if d<2 or d>=len(b) or p[a][0]!=a:
            continue
        last=max(i for i,c in enumerate(p,1) if a in c)
        for e in range(a+2,n):
            x=p[e-1]
            if x[0]<=a or p[e][0]<=a:
                break
            if control(x)<=d:
                continue
            j=sum(y>=a for y in x)
            if not 0<j<d or x[j:d]!=b[j:d] or any(
                 a not in chain(p,e,i) for i in range(j)):
                continue
            t=j+1
            high=b[:j]+x[j:]
            leaf=(a,)*j+x[j:]
            v=p[:a]+(leaf,)+tuple(tuple(y+int(y>a) for y in col) for col in p[a:])
            if natural(depths(v))!=v:
                continue
            stem=p[:a-1]+(high,(a,)*t+b[t:])
            cut=a not in p[last-1][t:]
            if cut:
                if (last!=n or control(p[-1])>t or p[-1].count(a)!=1 or p[-1][control(p[-1])-1]!=a
                        or a not in next((c for c in reversed(p[a:-1]) if a in c),())[t:]
                        or n>10):
                    continue
            q=stem+tuple(tuple(y+int(y>=a and not (cut and i==n and y==a)) for y in c)
                         for i,c in enumerate(p[a:],a+1))
            if natural(depths(q))!=q or not split_at(q,a,j,retain=d):
                continue
            if cut and not flex.witness(p,q,nodes=2500):
                continue
            z=Projected(a,e,t,add_before(p,a+1,e),v,q,cut)
            if verify:
                assert z.verify(p)
            yield z
