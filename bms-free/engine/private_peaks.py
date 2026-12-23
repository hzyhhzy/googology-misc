"""Comparison with Z [1]_h [1]_h and its decorated (h-1)-row domain.

All addresses absolute, most functions expect an ordinary parent table.
compare returns -1/0/1 or None. The test is complete at height three.
"""
from __future__ import annotations
from parents import Row, control, chain, expand, natural, depths, validate


def bound(h=3):
    if h<2:
        raise ValueError('height >= 2')
    return ((0,)*h,(1,)*h,(1,)*h)


def decorate(q: Row,marks) -> Row:
    """A bit inserts a private diagonal child in the extra row."""
    if len(q)!=len(marks):
        raise ValueError('need one bit per column')
    out=[]
    addr=[0]
    for c,b in zip(q,marks):
        out.append(tuple(addr[x] for x in c)+(0,))
        addr.append(len(out))
        if b:
            out.append((len(out),)*(len(c)+1))
    return tuple(out)


def compress(p: Row):
    """Return a lower table and its bit string if the table is decorated."""
    q=[]
    marks=[]
    addr={0:0}
    for i,c in enumerate(p,1):
        if c[-1]:
            if c!=(i-1,)*len(c) or not marks or marks[-1]:
                return None
            marks[-1]=True
        else:
            if any(x not in addr for x in c):
                return None
            q.append(tuple(addr[x] for x in c[:-1]))
            marks.append(False)
            addr[i]=len(q)
    return tuple(q),tuple(marks)


def marked_step(q,marks,k):
    """Direct fundamental sequence on the lower table with bits."""
    if not q or len(q)!=len(marks) or k<0:
        raise ValueError('invalid marked step')
    if marks[-1]:
        h=len(q[0])
        return (q+tuple((len(q)+i,)*h for i in range(k)),
                tuple(marks[:-1])+(False,)*(k+1))
    r=control(q[-1])
    u=q[-1][r-1] if r else len(q)
    return expand(q,k),tuple(marks[:-1])+tuple(marks[u-1:-1])*k


def obstruction(p: Row):
    """An easily checked lower witness. Requires an ordinary first row."""
    n=len(p)
    marked={}
    for e,c in enumerate(p,1):
        u=c[-1]
        if u:
            if e<n and p[e][0]>u:
                return ('return',e,e+1)
            marked.setdefault(u,[]).append(e)
    for v,peaks in marked.items():
        if len(peaks)>1:
            return ('chain',peaks[0],peaks[1])
        for u in chain(p,v,len(p[0])-2):
            if u in marked and marked[u][-1]>peaks[0]:
                return ('chain',peaks[0],marked[u][-1])
    return None


def envelope(p: Row):
    """Strengthen rows 2..h-2 and make the penultimate row nearest on row 1."""
    if not p:
        return ()
    h=len(p[0])
    if h<3:
        raise ValueError('envelope needs at least three rows')
    if h==3:
        return p
    up=[0]*(len(p)+1)
    for i,c in enumerate(p,1):
        a=c[-2]
        if a:
            while i>a:
                up[i]=max(up[i],a)
                i=p[i-1][0]
    return tuple((c[0],)*(h-2)+(up[i],c[-1]) for i,c in enumerate(p,1))


def compare(p: Row,*,assume_ordinary=False):
    """-1, 0 or 1. For h>3, return None if the two bounds are inconclusive."""
    if not p:
        return -1
    h=len(p[0])
    if h<2:
        raise ValueError('comparison needs at least two rows')
    if not assume_ordinary and natural(depths(p))!=p:
        raise ValueError('not ordinary')
    if h==2:
        from partial import two_row
        x=two_row(p)
        return (x>bound(h))-(x<bound(h))
    if not obstruction(p):
        if not obstruction(envelope(p)):
            return -1
        return None
    q=expand(p,1)
    if obstruction(q):
        return 1
    if not obstruction(envelope(p)):
        raise AssertionError('lost a lower witness')
    if not obstruction(expand(envelope(p),1)):
        return 0
    return None


def flatten(p: Row,*,trace=False):
    """Construct the decorated upper bound. Fails rather than guessing."""
    row=envelope(p)
    if obstruction(row):
        return None
    history=[]
    while True:
        h=len(row[0]) if row else 3
        # The first peak with a nested peak need not be outermost.
        # Choose a maximal interval with at least one such inner peak.
        last=0
        hit=None
        for e,c in enumerate(row,1):
            u=c[-1]
            if u:
                if last>u and (hit is None or u<hit[0]):
                    hit=(u,e)
                last=e
        if hit is None:
            break
        u,e=hit
        active={u}
        parts=[]
        for j in range(u+1,e):
            b=row[j-1]
            if b[-2] in active:
                assert not b[-1] and b[0] in active
                active.add(j)
            elif b[0] in active:
                parts.append([j,j])
            else:
                assert parts and b[0]>=parts[-1][0]
                parts[-1][1]=j
        out=list(row[:u-1])
        a,b=row[u-1][0],row[u-1][-2]
        for i,j in parts:
            shift=len(out)+1-i
            out.append((a,)*(h-2)+(b,0))
            for v in range(i+1,j+1):
                c=row[v-1]
                out.append((c[0]+shift,)*(h-2)+
                           (c[-2]+shift if c[-2]>=i else b,
                            c[-1]+shift if c[-1] else 0))
            a=b=i+shift
        new=len(out)+1
        out.append((a,)*(h-2)+(b,0))
        out.append((new,)*h)
        shift=len(out)-e
        for c in row[e:]:
            assert all(j<=u or j>e for j in c)
            out.append(tuple(new if j==u else j+shift if j>e else j for j in c))
        row=tuple(out)
        assert validate(row) and not obstruction(row)
        if trace:
            history.append((u,e,tuple(map(tuple,parts)),row))
    # Now the intervals are disjoint. Ordinary first-peak contraction.
    out=[]
    pos={0:0}
    end={c[-1]:e for e,c in enumerate(row,1) if c[-1]}
    i=1
    while i<=len(row):
        pos[i]=len(out)+1
        out.append(tuple(pos[x] for x in row[i-1]))
        if i in end:
            out.append((len(out),)*h)
            i=end[i]+1
        else:
            i+=1
    out=tuple(out)
    assert compress(out) is not None and len(out)<=len(p)
    return (out,history) if trace else out
