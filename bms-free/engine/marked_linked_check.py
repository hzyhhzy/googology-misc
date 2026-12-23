"""Rebuild the inclusions in marked-linked.zh-CN.md at any finite indices.

The code works with actual cuts, positions and row chains, without an
ordinal evaluator. Index k tests arbitrary repetitions. Round counts how
many original cycles precede the upper comparison, including a nontrivial
change of the low parents of the current copy of U.
"""
from __future__ import annotations

from parents import (Row, chain, control, covers, expand, lower, relative,
                     standard, validate)
from marked_linked import Part, Decision, constant, reanchor, stored, section
from marked_power import trim, project_test
from marked_return import exact, plug
from marked_round import absorb, cycle
from marked_spans import fence, repeat, repeat_check, connected
from marked_prefix import ordinary


def cut(p:Row):
    r=control(p[-1])
    return p[-1][r-1],r


def strengthen(p:Row,i:int,u:int,r:int):
    """At i retain the incoming low rows, restoring u's actual high rows."""
    out=p[:i-1]+(p[i-1][:r-1]+p[u-1][r-1:],)+p[i:]
    if out!=p:
        validate(out)
        # Only row r is needed to attach later material. If the higher
        # parents differ the original column is recovered by a descent.
        assert not p[i-1][r-1] or p[i-1][r-1] in chain(out,i,r-1)
        if not covers(p,out,range(1,len(p)+1)):
            assert exact(p[:i],out[:i],check=True)
    return out


def high_room(z:Row,b:int,start:int,head:int,end:int,word:Row,r:int):
    """The new value at b may use the actual high parents of the seam."""
    last=head+len(word)
    big=repeat(z,start,last,end)
    from marked_block import sealed
    assert sealed(big,b,last,r)
    assert all(b in chain(big,head,j) for j in range(r-1))
    h=z[b-1][:r-1]+z[head-1][r-1:]
    assert not z[b-1][r-1] or z[b-1][r-1] in chain(z,head,r-1)
    changed=z[:b-1]+(h,)+word+relative(big[last:],last+1,b+len(word)+1)
    validate(changed)
    assert covers(changed[:b+len(word)],z,(*range(1,b),*range(head,head+len(word)+1)))
    return changed


def station(p:Row,i:int,q:Row,turn:int=0):
    """Place q's u-column at i in the stated original cycle."""
    u,r=cut(p)
    v=i+turn*(len(p)-u)
    z=expand(p,turn+1,limit=v)
    return strengthen(z,v,u,r)+relative(q[u:],u,v)


def image(s:Part,m:int):
    """Source positions (starting at d) of the contracted arm up to its end."""
    assert not s.power
    p=s.local.original
    im=list(range(1,len(p)+1))
    for op in s.local.steps:
        w=len(op.gate)-op.a
        im=im[:op.a-1]+im[op.a-1+op.d*w:]
        assert covers(op.result,p,im)
    assert len(im)==len(s.local.result)
    return tuple(s.d+v-m for v in im[m-1:])


def lower_return(p:Row,s:Part,k:int):
    """Choose one segment in every even cycle and insert E from odd cycles."""
    u,r=cut(p)
    n=len(p)
    w=n-u
    a=s.i
    m=len(stored(p,a))+1
    h=s.representative()
    pos=image(s,m)
    assert pos[-1]==s.j+int(s.protected)
    if len(pos)==1:
        assert h==p[:-1]+(constant(u,r,len(p[0])),)
        assert covers(expand(h,k),expand(p,k),range(1,len(expand(h,k))+1))
        return True
    whole=expand(p,2*k+2)
    ids=[]
    for b in range(k,-1,-1):
        before=len(whole)
        start=a+2*b*w
        f=u+(2*b+1)*w
        end=start+2*w
        if s.protected:
            op=fence(whole,start,r+1)
            assert op and not op.exception
            whole=op.result
            f+=1
            end+=1
        first=start+s.d-a
        word=relative(p[u:-1],u,start)
        whole=high_room(whole,start,first,f,end,word,r)
        use=[*range(start,start+w),*(start+w+v-s.d for v in pos[:-1])]
        ids=use+[v+len(whole)-before for v in ids]
    assert covers(expand(h,k),whole,(*range(1,u),*ids))
    return True


def lower_power(p:Row,s:Part,k:int,level:int):
    """One step W^k -> W^(k+1), including a full E in the base case."""
    u,r=cut(p)
    b=s.i
    h=s.result
    n=len(p)
    v=s.d
    y=v+s.escape-len(stored(p,b))-1
    a=s.row
    ids=tuple(range(v,y+1))
    z=p
    if s.protected:
        op=fence(p,b,r+1)
        assert op and op.l==n
        z=op.result
    x=len(z)
    assert u in chain(z,y,a-1)
    assert not any(b<t<v or t==b and j>r
                   for c in z[v-1:] for j,t in enumerate(c,1))
    old=expand(h,k-1) if k else p[:-1]
    nxt=expand(h,k)
    assert nxt==old+relative(h[n-1:-1],n,len(old)+1)
    mid=plug(z,old,u,r)
    last=len(mid)
    if k:
        assert mid[-1][a-1]==x and control(mid[-1])==a
        duplicate=lower(mid)
        extra=expand(mid,level+2)
        assert connected(extra,v,last+last-x)
        assert repeat(extra,v,last,last+last-x)[:last]==duplicate
    else:
        extra=plug(z,expand(p,1),u,r)
        orig=expand(p,2)
        if s.protected:orig=fence(orig,b,r+1).result
        assert extra==orig and extra[:last]==mid
        duplicate=repeat(extra,v,last,last+1)[:last]
        assert duplicate==mid
        assert repeat_check(extra,v,last,last+1,level)
    ins=strengthen(z[:b],b,u,r)+relative(old[u:],u,b)
    if k:
        weak=trim(duplicate,last,a,b)
        assert covers(weak,duplicate,range(1,last+1))
        assert project_test(ins,weak,b,x,a,tuple(range(x+1,last+1)),level)
    else:
        assert covers(ins,duplicate,(*range(1,b),*range(x,last+1)))
    orig=mid if k else extra
    final=ins+relative(orig[v-1:],v,len(ins)+1)
    validate(final)
    shift=len(ins)+1-v
    end=y+shift
    weak=trim(final,end,a,u)
    assert covers(weak,final,range(1,end+1))
    im=(*range(b+1,len(ins)+1),*(j+shift for j in ids))
    assert project_test(nxt,weak,u,b,a,im,level)
    return True


def storage(p:Row,op:Decision,s:Part,k:int,turn:int):
    """Return M at the current i, the index of the saved copy and its end."""
    u,r=cut(p)
    n=len(p)
    w=n-u
    i=s.i
    root=i+w*turn
    h=op.result
    base=station(p,i,h,turn)
    assert expand(base,k)==station(p,i,expand(h,k),turn)
    top=expand(base,k+1)
    old=expand(base,k)
    height=len(p[0])
    if not op.power:
        saved=base[-1][r-1]+len(h)-u
        assert saved==root+len(h)-u
        big=top
        end=root+w
        if len(h)>n:
            assert absorb(base,end,k+1)==big+relative(base[end-1:],end,len(big)+1)
        else:
            assert h==p[:-1]+(constant(u,r,height),)
            c=cycle(base,k+1)
            q=top+(constant(root,r,height),)
            assert covers(q,c,range(1,len(c)+1))
    else:
        start=root+w
        saved=len(old)+1
        low=old+(constant(root,r,height),)
        assert exact(low,top,check=True)
        big=expand(low,1)
        assert exact(big,top,check=True)
        more=top+relative(base[start-1:],start,len(top)+1)
        assert expand(more,k)==expand(base,2*k+2)
    validate(big)
    assert big[:root+w-1]==station(p,i,p[:-1],turn)
    assert big[saved-1][r-1:]==p[u-1][r-1:]
    assert all(root in chain(big,saved,j) for j in range(r-1))
    assert big[saved:]==relative(old[root:],root,saved)
    assert not any(root<t<root+w for c in big[root+w-1:] for t in c)
    return big,saved


def verify_upper(p:Row,op:Decision,s:Part,k:int,turn:int):
    """Recover a full linked section. Verify the last embedding after one cut."""
    n=len(p)
    u,r=cut(p)
    w=n-u
    off=w*turn
    i=s.i
    root=i+off
    m=len(stored(p,i))+1
    q=s.local.original
    big,saved=storage(p,op,s,k,turn)
    # Uniform comparison over the image of E.
    im=(*range(1,u),*range(root,root+w))
    assert covers(p[:-1],big,im)
    key=big+reanchor(relative(s.result[n-1:],n,len(big)+1),u,root)
    validate(key)
    assert exact(s.result,op.result,check=True)
    if s.power:
        v=trim(q,s.escape,s.row,i)
        assert exact(s.local.result,v,check=True)
    else:
        v=s.local.result
        assert s.global_arm.original==s.representative()
    extra=reanchor(relative(v[m-1:],m,len(big)+1),i,root)
    assert big+extra==big+reanchor(relative(s.representative()[n-1:
                   -1 if s.power else None],n,len(big)+1),u,root)
    # Restore G_i before the saved material. The changed prefix need only
    # have a true descent in the unshifted first round.
    original=station(p,i,p[:-1])
    g=stored(p,i)
    assert standard(g)
    assert exact(g,original,check=True)
    moved=expand(p,turn+1,limit=len(g)+off)
    if i!=u:
        moved=moved[:-1]+relative(g[-1:],u,u+off)
    assert covers(g,moved,(*range(1,u),*range(u+off,len(moved)+1)))
    assert strengthen(moved[:root],root,u,r)==big[:root]
    buf=big[root+w-1:]
    assert not any(root<t<root+w for c in buf+extra for t in c)
    before=moved+relative(buf,root+w,len(moved)+1)
    saved+=len(moved)-(root+w-1)
    assert covers(g,before,(*range(1,u),*range(u+off,len(moved)+1)))
    def mapped(v):
        return v if v<u else v+off if v<m else len(before)+1+v-m
    rebuilt=before+tuple(tuple(map(mapped,c)) for c in q[m-1:])
    validate(rebuilt)
    assert rebuilt[-1][r-1]==root
    after=expand(rebuilt,1)
    target=station(p,s.j,expand(op.result,k),turn)
    # Carry the stored tail through the new seam. Skip the first seam and
    # use the later copy of the saved head itself as j.
    first=len(before)+1
    destination=saved+len(rebuilt)-root
    if s.protected:
        take=(*range(1,root),*range(first,len(rebuilt)))
    else:
        take=(*range(1,s.d+off),*range(first,len(rebuilt)))
    assert len(take)==s.j+off-1
    assert covers(target,after,(*take,*range(destination,destination+len(target)-len(take))))
    return True


def check(p:Row,op:Decision,k:int=1,*,turn:int=0,level:int=1,all_lower=False):
    """All the placements and finite-index proof calls at fixed parameters."""
    assert k>=0 and turn>=0 and level>=0
    validate(p)
    assert standard(stored(p,op.parts[-1].i))
    n=len(p)
    u,r=cut(p)
    unit=p[:-1]+(constant(u,r,len(p[0])),)
    assert covers(expand(unit,k),expand(p,k),range(1,len(expand(unit,k))+1))
    for b,s in enumerate(op.parts):
        if b==op.best or all_lower:
            if s.power:
                assert lower_power(p,s,k,level)
            else:
                assert lower_return(p,s,k)
        assert verify_upper(p,op,s,k,turn)
    return True
