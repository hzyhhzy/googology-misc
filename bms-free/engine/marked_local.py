"""Local period witnesses with an immovable prefix.

Finding a witness is heuristic. Acceptance uses its actual prefix, last
projection, and restoring descent. It does not assume a new standard domain.
"""
from __future__ import annotations
from parents import (Row, expand, control, relative, validate, diagonal, covers,
                     compressed_path, replay_compressed)
from ordinary_general import merge, project_gate
from marked_prefix import Front, ordinary, attach_front, ordinary_front
from ordinary_siblings import erase


def relative_front(p:Row,u:int,r:int,*,check:int|None=None):
    """A certified ordinary step after deleting a fixed background.

    At a seam equal to u we can change only the first s-1 rows. At a
    later seam there is no restriction on the head at u.
    """
    from ordinary_general import locate,step
    from partial import sub
    if u<=1 or any(0<y<u for c in p[u:] for y in c):
        return
    z=sub(p,u-1,len(p))
    hit=locate(z)
    if not hit or not ordinary(z[:hit[0]]):
        return
    x=hit[0]
    gen=step(z[:x])
    if gen.a==1 and (gen.s<r or any(p[u-1][gen.s-1:])):
        return
    op=ordinary_front(z,x,check=check)
    # Both sides contain the same head, followed by relative addresses.
    assert op.result[0]==z[0]
    def attached(t:Row):
        return p[:u]+relative(t[1:],1,u)
    q=attached(op.result)
    if check is not None:
        validate(q)
        assert p==attached(z) and q>p
    return Front('relative-'+op.kind,x+u-1,op.a+u-1,op.t+u-1,
                 attached(op.q),q)


def local_sibling(p:Row,u:int,r:int,*,check:int|None=None):
    """Erase a younger-larger pair after the fixed boundary, using descent."""
    if not ordinary(p):
        return
    for op in erase(p,verify=check is not None,covers=False):
        if op.start>u:
            return op


def search(p:Row,u:int,r:int):
    """After a cut outside this region, restart from a diagonal continuation."""
    n=len(p)
    d=diagonal(len(p[0]),n)
    state=p[:u]+d[u:]
    gate=None
    for i in range(u,n):
        c=p[i]
        if c==state[i]:
            continue
        high,low=merge(p,state[i],c)
        if high:
            s=control(high)
            v=high[s-1]
            gate=p[:i]+(high,) if (v>u or v==u and s>=r) else None
        if low:
            if gate:
                return i+1,low,gate
            return
        if gate is None:
            state=p[:i+1]+d[i+1:]
        else:
            w=i+1-v
            state=expand(gate,(n-i+w-1)//w,limit=n)


def local_body(p:Row,u:int,r:int,*,check:int|None=None):
    """Verified internal body formulas. Reject any uncovered configuration."""
    hit=search(p,u,r)
    if not hit:
        return
    x,c,g=hit
    s=control(g[-1])
    a=g[-1][s-1]
    w=len(g)-a
    if s<2 or a<u or a==u and s<r or not ordinary(g) or not ordinary(p[:x]):
        return
    d,t=divmod(x-a,w)
    if not t:
        if control(c)!=s:
            return
        d-=1
    v=a+d*w
    if d<1 or v>=x or p[x-1][0]<v:
        return
    if expand(g,d,limit=x-1)!=p[:x-1]:
        return
    m=control(p[x-1])
    root=p[x-1][m-1]
    if any(a<=y<v for y in p[x-1]) or (root==v and m<s):
        return
    q=p[:a]+relative(p[v:x],v,a)
    if q<g or q<=p[:len(q)]:
        return
    try:
        validate(q)
    except ValueError:
        return
    if not ordinary(q) or not covers(q,p[:x],(*range(1,a),*range(v,x+1))):
        # A itself maps to v here. Keeping A in this particular check would
        # miss a reference to v in the copied part.
        return
    if q==g:
        if p[:x]!=expand(g,d)+relative(g[-1:],a,a+d*w):
            return
    else:
        ref=expand(q,len(g))
        path=compressed_path(g,ref,count=check is not None)
        if path is None:
            return
        if check is not None:
            assert replay_compressed(ref,g,path)==g
    op=project_gate(p[:x],hit)
    assert op.q==q and op.v==v and not op.seam and not op.active
    if check is not None:
        if q==g:
            assert expand(p[:x],check)==expand(q,d+check)
        else:
            from ordinary_critical import Critical
            Critical(g,s,a,w,d,x-v,op.kind,q)._body(p[:x],check)
    return attach_front(p,op,check=check)
