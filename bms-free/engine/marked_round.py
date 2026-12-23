"""Compare return segments after a common prefix and absorb stored copies.

No conjectured comparison is used. See marked-round.zh-CN.md for the
proof, in particular why the common prefix can contain the whole P[0].
"""
from __future__ import annotations

from typing import NamedTuple
from parents import (Row, chain, control, covers, expand, matrix_text,
                     parse, relative, validate)
from marked_block import rooted, sealed
from marked_loops import Combination, Segment, attach, segment, verify_lower
from marked_recover import comparison, possible
from marked_return import exact, plug
from marked_spans import fence, repeat, repeat_check


def cuts_at(p:Row):
    """All possible seams of the given height on the preceding chain."""
    if not p:
        return ()
    r=control(p[-1])
    if r<2:
        return ()
    u=p[-1][r-1]
    return tuple(reversed(tuple(i for i in chain(p,len(p),r-2)
                           if i>=u and p[i-1][r-1:]==p[u-1][r-1:])))


def split(p:Row,cuts=None):
    if not p or (r:=control(p[-1]))<2:
        return
    u=p[-1][r-1]
    seq=cuts_at(p) if cuts is None else tuple(cuts)
    if (len(seq)<2 or seq[0]!=u or seq[-1]>=len(p)
            or tuple(sorted(set(seq)))!=seq):
        return
    pieces=[]
    for i,j in zip(seq,seq[1:]+(len(p),)):
        part=segment(p,u,r,i,j)
        if not part:
            return
        pieces.append(part)
    return tuple(pieces)


def cycle(h:Row,k:int):
    """k+1 passes round h. The last control still points to the first u."""
    r=control(h[-1])
    u=h[-1][r-1]
    d=k*(len(h)-u)
    return expand(h,k)+(tuple(y+d for y in h[-1][:r-1])+h[-1][r-1:],)


def absorb(h:Row,d:int,k:int,test:int=1):
    """Verify H[k] followed by H[d:] (1-based, inclusive) has rank H."""
    assert k>=0 and test>=0
    r=control(h[-1])
    u=h[-1][r-1]
    assert 2<=r and u<d<len(h) and rooted(h,d,len(h))
    assert not any(u<y<d for c in h[d-1:] for y in c)
    a=cycle(h,k)
    validate(a)
    assert expand(a,test)==expand(h,(k+1)*(test+1)-1)
    end=len(a)-1
    big=repeat(a,d,end,end+1)
    assert repeat_check(a,d,end,end+1,test)
    q=a[:-1]+relative(h[d-1:],d,end+1)
    validate(q)
    assert covers(h,q,(*range(1,d),*range(end+1,len(q)+1)))
    assert covers(q,big,(*range(1,len(q)),len(big)))
    return q


class Round(NamedTuple):
    parts:tuple[Segment,...]
    best:int
    steps:int
    result:Row

    @property
    def kind(self):
        return 'round'

    def verify(self,p:Row,k:int=1):
        """Check all decompositions, comparisons and embeddings at index k."""
        validate(p)
        assert k>=0
        parts,best,steps,h=self
        a=parts[best]
        x=len(p)
        r=control(p[-1])
        u=p[-1][r-1]
        assert parts==split(p,[s.start for s in parts])
        assert len(a.packed)>u+1 and h==attach(p[:-1],a.packed,u)
        validate(h)
        # For the lower bound use the passive interval P[0] from the
        # *next whole round*. Its first position is always u.
        whole=a._replace(start=u,passive=p[:-1])
        op=Combination(u,r,(whole,a),0,1,(),h)
        assert verify_lower(p,op,k)
        for part in parts:
            if part.protected:
                sep=fence(part.raw,u,r+1)
                assert sep and sep.result==part.packed
                sep.verify(part.raw,k)
            if len(part.packed)>u+1:
                z=attach(p[:-1],part.packed,u)
                assert comparison(z,h,x,steps=steps,check=k)
            verify_upper(p,self,part,k)
        return True


def verify_upper(p:Row,op:Round,s:Segment,k:int):
    """Construct F_s(H[k]) from the upper comparison. See the paper proof."""
    r=control(p[-1])
    u=p[-1][r-1]
    x=len(p)
    h=op.result
    w=len(h)-u
    unfilled=not s.protected and len(s.passive)>u
    t=k+int(unfilled)
    old=expand(h,t)
    goal=plug(s.active,old,u,r)
    if len(s.active)==u+1:
        # The first seam has all the low paths to u.
        z=expand(h,t+1)
        assert covers(goal,z,(*range(1,u+1),*range(u+w,len(z)+1)))
    else:
        # The new earlier material in old lies entirely before x's image.
        big=absorb(h,x,t)
        assert big==attach(old,op.parts[op.best].packed,u)
        z=attach(old,s.packed,u)
        assert z[:len(old)]==big[:len(old)]
        assert z[len(old):]==relative(attach(p[:-1],s.packed,u)[x-1:],x,len(old)+1)
        validate(z)
        y=expand(z,1)
        # In the protected case send u to the inserted separator of row r+1.
        first=len(old)+1 if s.protected else u
        im=(*range(1,u),first,*range(len(old)+1+int(s.protected),
                                    len(z)+len(old)-u+1))
        assert covers(goal,y,im)
    if unfilled:
        # The next H-group begins with E. Borrow the appropriate part
        # of E as the passive interval of s, before the original active tree.
        f=len(s.active)+s.start-u
        last=f+len(s.passive)-u
        witness=len(s.active)+w
        assert last<witness<=len(goal)
        room=repeat(goal,u+1,last,witness)
        assert repeat_check(goal,u+1,last,witness)
        assert covers(s.passive,room,(*range(1,u),*range(f,last+1)))
        assert sealed(room,u,last,r)
        full=s.passive+relative(room[last:],last+1,len(s.passive)+1)
        assert full==plug(s.raw,old,u,r)
    else:
        full=goal
    target=plug(s.raw,expand(h,k),u,r)
    assert full[:len(target)]==target
    return True


def round_step(p:Row,cuts=None,*,steps=12,check:int|None=None):
    """One common prefix P[0] for every comparison, at any number of seams."""
    if check is not None:
        validate(p)
    parts=split(p,cuts)
    if not parts:
        return
    u=parts[0].start
    arms={attach(p[:-1],g.packed,u):i for i,g in enumerate(parts)
          if len(g.packed)>u+1}
    for h in sorted(arms,reverse=True):
        if all(z==h or possible(z,h,len(p),steps) for z in arms):
            op=Round(parts,arms[h],steps,h)
            if check is not None:
                op.verify(p,check)
            return op


if __name__=='__main__':
    from argparse import ArgumentParser
    cmd=ArgumentParser(description=__doc__)
    cmd.add_argument('columns',nargs='+')
    cmd.add_argument('--cuts',type=int,nargs='+')
    cmd.add_argument('--check',type=int,default=2)
    cmd.add_argument('--steps',type=int,default=12)
    args=cmd.parse_args()
    p=parse(' '.join(args.columns))
    validate(p)
    hit=round_step(p,args.cuts,steps=args.steps,check=args.check)
    if hit:
        print('cuts',[s.start for s in hit.parts])
        print('selected',hit.parts[hit.best].start)
        print('result',matrix_text(hit.result))
        from marked_prefix import ordinary
        if ordinary(hit.result):
            from ordinary_total import normalize
            print('normal',matrix_text(normalize(hit.result)))
    else:
        print('no certificate')
