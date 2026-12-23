"""Verify the longer common prefix used for the shortened return S."""
from __future__ import annotations

from parents import (Row, chain, control, covers, expand, lower, relative,
                     standard, validate)
from marked_block import rooted
from marked_context import Rewrite
from marked_linked import Decision, constant, stored
from marked_linked_check import image, verify_upper, high_room, strengthen
from marked_return import exact, plug
from marked_spans import fence, repeat, connected
from marked_power import trim, project_test


def unit_mask(short:Row,e:Row,u:int,r:int,k:int,times:int):
    """Every retained group can be weakened to the longer E."""
    unit=e+(constant(u,r,len(e[0])),)
    head=constant(u,r-1,len(e[0]))[:r-1]+short[u-1][r-1:]
    turn=expand(short,times)
    assert exact(e,turn,check=True)
    z=expand(short,(times+1)*(k+1)-1)
    width=len(turn)-u+1
    aligned=turn
    for v in range(k):
        pos=u+v*width
        aligned+=relative((head,)+relative(turn[u:],u,u+width),u,pos)
    assert covers(aligned,z,range(1,len(z)+1))
    assert expand(unit,k)==e+tuple(c for v in range(k) for c in relative(
        (head,)+relative(e[u:],u,len(e)+1),u,u+v*(len(e)+1-u)))
    return True


def put(z,i,start,head,end,word,given,r):
    """The copied S[times] genuinely descends to E, keeping its u."""
    filled=high_room(z,i,start,head,end,given,r)
    shortened=filled[:i]+word+relative(filled[i+len(given):],i+len(given)+1,i+len(word)+1)
    validate(shortened)
    return shortened


def take(short:Row,p:Row,s,k:int,times:int):
    """Lift a selected earlier part after E using a whole group of S-copies."""
    n=len(p)
    r=control(short[-1])
    u=short[-1][r-1]
    gap=len(short)-u
    m=len(stored(p,s.i))+1
    target=s.representative()
    if not s.power:
        pos=image(s,m)
        if len(pos)==1:return True
    else:
        pos=tuple(range(s.d,s.d+1+s.escape-m))
    stride=(times+2)*gap
    cycles=1 if s.power else k+1
    z=expand(short,(times+2)*cycles)
    turn=expand(short,times)
    ids=[]
    for c in range(cycles-1,-1,-1):
        orig=len(z)
        i=s.i+c*stride
        head=u+c*stride+gap
        end=i+stride
        if s.protected:
            sep=fence(z,i,r+1)
            assert sep and not sep.exception
            z=sep.result
            head+=1
            end+=1
        start=i+s.d-s.i
        z=put(z,i,start,head,end,relative(p[u:-1],u,i),relative(turn[u:],u,i),r)
        last=pos if s.power else pos[:-1]
        ids=[*range(i,i+n-u),*(i+n-u+j-s.d for j in last),
             *(a+len(z)-orig for a in ids)]
    if s.power:
        weak=trim(z,ids[-1],s.row,u)
        assert covers(weak,z,range(1,len(weak)+1))
        assert project_test(target[:-1],weak,u,s.i,s.row,tuple(ids[1:]),k)
    else:
        assert covers(expand(target,k),z,(*range(1,u),*ids))
    return True


def more(short:Row,p:Row,s,k:int):
    """One induction step for the earlier forest case."""
    assert k>0 and s.power
    r=control(short[-1])
    u=short[-1][r-1]
    b=s.i
    v=s.d
    h=s.result
    m=len(stored(p,b))+1
    y=v+s.escape-m
    a=s.row
    old=expand(h,k-1)
    nxt=expand(h,k)
    z=short
    if s.protected:
        sep=fence(short,b,r+1)
        assert sep and sep.l==len(short)
        z=sep.result
    x=len(z)
    mid=plug(z,old,u,r)
    last=len(mid)
    assert mid[-1][a-1]==x and control(mid[-1])==a
    extra=expand(mid,2)
    assert connected(extra,v,last+last-x)
    dup=repeat(extra,v,last,last+last-x)[:last]
    assert dup==lower(mid)
    ins=strengthen(z[:b],b,u,r)+relative(old[u:],u,b)
    weak=trim(dup,last,a,b)
    assert covers(weak,dup,range(1,last+1))
    assert project_test(ins,weak,b,x,a,tuple(range(x+1,last+1)),k)
    final=ins+relative(mid[v-1:],v,len(ins)+1)
    validate(final)
    end=y+len(ins)+1-v
    weak=trim(final,end,a,u)
    assert covers(weak,final,range(1,end+1))
    assert project_test(nxt,weak,u,b,a,tuple(range(b+1,end+1)),k)
    return True


def primary(p:Row,op:Rewrite,k:int=1):
    """Check both the old and new regular winners, then the earlier period."""
    x,b,r,u=op.info[:4]
    p=p[:x]
    e=p[:-1]
    short=p[:b-1]+(op.info.high,)
    assert standard(stored(p,b)) and lower(short)==strengthen(p[:b],b,u,r)
    times=1+(x-b)//(b-u)
    assert unit_mask(short,e,u,r,k,times)
    d=op.decision
    assert d
    parts=d.parts[:-1]
    i=next((j for j,s in enumerate(parts) if s.result==op.left),-1)
    small=Decision(parts,i,op.left)
    for s in parts:
        assert take(short,p,s,k,times)
        if k and s.power:assert more(short,p,s,k)
        assert verify_upper(p,small,s,k,0)
    if op.kind in ('right','forest'):
        h=d.parts[-1].result
        assert op.left<h and exact(op.left,h,check=True)
        assert rooted(op.left,x,len(op.left)) and rooted(h,x,len(h))
        assert op.left[x-1][0]==h[x-1][0]==u
        a=d.parts[-1].representative()
        assert op.front==short+relative(a[x-1:],x,b+1)
        enlarged=op.left+relative(a[x-1:],x,len(op.left)+1)
        validate(enlarged)
    else:
        assert op.left==d.result and op.front==short
    return True
