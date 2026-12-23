"""Cofinal coverage with real lowerings at selected positions.

Positions and rows are 1-based in the certificate. Numbers in a table are
absolute parent addresses. The finite comparison is independent of the
heuristic which found it. See marked-frame.zh-CN.md.
"""
from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from parents import (Row, Column, chain, control, expand, validate, seek,
                     covers, parse, matrix_text)
from periodic import pattern


def incoming(p:Row):
    """Highest incoming row, omitting only the final control edge."""
    use=[0]*len(p)
    r=control(p[-1])
    for c in p[:-1]+(p[-1][:max(0,r-1)],):
        for j,y in enumerate(c,1):
            if y:
                use[y]=max(use[y],j)
    return use


def reaches(p:Row, c:Column, wanted:Column):
    return all(not y or c[j]==y or c[j] and y in chain(p,c[j],j)
               for j,y in enumerate(wanted))


def choose(p:Row,z:int,lock:int,wanted:Column):
    """Find H on the same-width descent, locking the first 'lock' rows."""
    orig=p[z-1]
    if reaches(p,orig,wanted):
        return orig
    if not reaches(p,orig[:lock],wanted[:lock]):
        return
    @lru_cache(None)
    def visit(i:int,j:int):
        c=p[i-1]
        if j>=len(c) or not wanted[j]:
            return c[j:]
        y=wanted[j]
        d=c[j]
        if d<y or d!=y and y not in chain(p,d,j):
            return
        rem=visit(i,j+1)
        if rem is not None:
            return (d,)+rem
        while d!=y:
            prev=d
            d=p[prev-1][j]
            rem=visit(prev,j+1)
            if rem is not None:
                return (d,)+rem
    high=visit(z,lock)
    if high is not None:
        return orig[:lock]+high


class Frame(NamedTuple):
    v:int
    periods:int
    where:tuple[int,...]    # images of positions [v,x)
    columns:Row             # after the allowed same-width lowerings

    def stable(self,p:Row):
        """Can keep simultaneous low reattachments at v, when q ends at v."""
        return self.where[0]==self.v and self.columns[0]==p[self.v-1]

    def matches(self,p:Row,q:Row):
        v,k,im,h=self
        if not p or not q:
            return False
        r=control(p[-1])
        if r<1 or control(q[-1])!=r or len(p[0])!=len(q[0]):
            return False
        u=p[-1][r-1]
        if not (u==q[-1][r-1] and u<v<len(p) and v<=len(q) and k>=1
                and p[:v-1]==q[:v-1] and len(im)==len(h)==len(p)-v):
            return False
        pos=(*range(v),*im)
        next_start=u+k*(len(q)-u)
        if pos[-1]>=next_start or any(i>=j for i,j in zip(pos,pos[1:])):
            return False
        big=expand(q,k,limit=next_start)
        if any(pos[y] not in chain(big,next_start,j)
               for j,y in enumerate(p[-1][:r-1])):
            return False
        use=incoming(p)
        for i,(z,c) in enumerate(zip(im,h),v):
            actual=big[z-1]
            if len(c)!=len(p[0]) or c[:use[i]]!=actual[:use[i]]:
                return False
            if c!=actual and seek(big[:z-1],actual,c) is None:
                return False
            if not reaches(big,c,tuple(pos[y] for y in p[i-1])):
                return False
        return True

    def verify(self,p:Row,q:Row,k:int=1):
        """Replay downward edits in the expansion for this k. No rank oracle."""
        validate(p)
        validate(q)
        assert k>=0 and self.matches(p,q)
        v,n,im,h=self
        r=control(p[-1])
        u=p[-1][r-1]
        stride=n*(len(q)-u)
        target=expand(p,k)
        big=expand(q,n*(k+1)-1)
        pos=list(range(u))
        lowered=[None]*u
        for i in range(k+1):
            off=i*stride
            pos.extend(range(u+off,v+off))
            lowered.extend([None]*(v-u))
            pos.extend(w+off for w in im)
            lowered.extend(tuple(y+off if y>=u else y for y in c) for c in h)
        assert len(pos)==len(target)+1==len(lowered)
        work=big
        # Shorten from the right. Each unprocessed position keeps its address.
        for i in reversed(range(1,len(target)+1)):
            z=pos[i]
            after=len(target)-i
            tail=tuple(tuple(pos[y] if y<=i else z+y-i for y in c)
                       for c in target[i:])
            small=big[:z]+tail
            validate(small)
            assert covers(small,work,(*range(1,z+1),
                                     *range(len(work)-after+1,len(work)+1)))
            actual=big[z-1]
            c=lowered[i] or actual
            if c!=actual:
                lock=max((j for col in tail for j,y in enumerate(col,1)
                          if y==z),default=0)
                assert c[:lock]==actual[:lock]
                assert seek(big[:z-1],actual,c) is not None
            mid=big[:z-1]+(c,)+tail
            validate(mid)
            col=tuple(pos[y] for y in target[i-1])
            work=big[:z-1]+(col,)+tail
            validate(work)
            assert covers(work,mid,range(1,len(mid)+1))
        assert work==target
        return True


def find_frame(p:Row,q:Row,v:int,*,nodes:int|None=3000,
               periods:int|None=None,stable:bool=False):
    """Finite sufficient condition for rho(p)<=rho(q), uniform before v.

    If no witness is found this does not decide the comparison.
    """
    if not p or not q or len(p[0])!=len(q[0]):
        return
    x=len(p)
    r=control(p[-1])
    if r<1 or control(q[-1])!=r:
        return
    u=p[-1][r-1]
    if q[-1][r-1]!=u or not u<v<x or v>len(q) or p[:v-1]!=q[:v-1]:
        return
    w=len(q)-u
    periods=periods or x-v+1
    if periods<1:
        return
    allowed=pattern(q).spine
    use=incoming(p)
    need=[[] for _ in range(x)]
    for j,z in enumerate(p[-1][:r-1]):
        need[z].append(j)
    big=expand(q,periods-1)
    pos=list(range(v))
    cols=[]

    def visit(i):
        nonlocal nodes
        if i==x:
            count=(pos[-1]-u)//w+1
            op=Frame(v,count,tuple(pos[v:]),tuple(cols))
            if op.matches(p,q):
                return op
            return
        last=pos[-1]
        end=min(u+((last-u)//w+2)*w,len(big)-(x-1-i)+1)
        if stable and i==v:
            end=min(end,v+1)
        for z in range(last+1,end):
            if nodes is not None:
                if nodes<=0:
                    return
                nodes-=1
            if any(u+(z-u)%w not in allowed[j] for j in need[i]):
                continue
            wanted=tuple(pos[y] for y in p[i-1])
            h=choose(big,z,use[i],wanted)
            if h is None or stable and i==v and h!=p[i-1]:
                continue
            pos.append(z)
            cols.append(h)
            hit=visit(i+1)
            if hit:
                return hit
            pos.pop()
            cols.pop()
    return visit(v)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('v',type=int)
    parser.add_argument('small')
    parser.add_argument('large')
    parser.add_argument('--check',type=int,default=2)
    args=parser.parse_args()
    p=parse(args.small)
    q=parse(args.large)
    validate(p)
    validate(q)
    hit=find_frame(p,q,args.v)
    if hit:
        hit.verify(p,q,args.check)
        print('periods',hit.periods,'images',hit.where)
        print('columns',matrix_text(hit.columns))
    else:
        print('no frame found')
