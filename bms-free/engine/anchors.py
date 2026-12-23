"""Place any r-row standard continuation at a higher-row standard address.

The constructive version records each actual expansion and number of tail
deletions. It does not test the final table to discover a path.
"""
from __future__ import annotations
from parents import (Row, Column, diagonal, standard, standard_path, validate,
                     expand, replay, chain, control, fmt, parse, compressed_path)
from layers import same
from partial import sub


def root_of(row: Row, address: int, j: int) -> int:
    """Top of a parent chain, with a zero-based row index."""
    while row[address-1][j]:
        address=row[address-1][j]
    return address


def check_next(row: Row) -> bool:
    """Check the last position of the standard-table root lemma."""
    x=row[-1][0]
    if not x:
        return True
    m=row[-1].count(x)
    for j in range(m):
        z=root_of(row,x,j)
        if row[z][:m]!=(z,)*m:
            return False
    return True


def block(s: Row,r: int) -> Row:
    """Largest r-block <= s. Requires s nonempty standard and r < height."""
    h=len(s[0])
    if not 1<=r<h:
        raise ValueError('need at least r+1 rows')
    for i in range(1,len(s)):
        c=s[i]
        d=control(c)
        if not d or (d<r and c[d-1]==1 and c[0]==1):
            return s[:i]
        if d==r and c[0]==1 and (i+1==len(s) or s[i+1][:r+1]!=(i+1,)*(r+1)):
            return s[:i]
    return s


def following(c: Row,r: int) -> Row:
    h=len(c[0])
    if len(c)==1:
        return c+(same(1,r+1,h),)
    return c+(same(1,r,h),same(len(c)+1,r+1,h))


def starter(prefix: Row,a: int,r: int) -> Row:
    h=len(prefix[0])
    if not 1<=a<=len(prefix) or not 1<=r<h:
        raise ValueError('no such address or row')
    if a==len(prefix):
        return prefix+(same(a,r+1,h),)
    if prefix[a][:r+1]!=(a,)*(r+1):
        raise ValueError('the address has no immediate high successor')
    return prefix+(same(a,r,h),same(len(prefix)+1,r+1,h))


def place(prefix: Row,a: int,t: Row) -> Row:
    """Replace the first root of t by a, putting its other columns after prefix."""
    if not t:
        raise ValueError('the continuation must contain its root')
    d=len(prefix)-1
    h=len(prefix[0])
    return prefix+tuple(tuple(a if x==1 else x+d if x else 0 for x in c)
                        +(0,)*(h-len(c)) for c in t[1:])


def construct(prefix: Row,a: int,t: Row,*,verify=True):
    """Prove standardness by induction on the width of the continuation."""
    h,r=validate(prefix),validate(t)
    start=starter(prefix,a,r)
    if not standard(start) or not standard(t):
        raise ValueError('both the starter and continuation must be standard')
    state=start
    path=[]

    def move(k,width):
        nonlocal state
        s=expand(state,k)
        assert 0<=width<=len(s)
        path.append((k,len(s)-width))
        state=s[:width]

    def trim(w):
        assert w<=len(state)
        if w<len(state):
            move(0,w)

    def reduce_to(c,keep):
        """Reduce the last column to c, preserving a follower on the final step."""
        assert state[-1]>c
        w=len(state)
        while state[-1]!=c:
            assert state[-1]>c
            after=expand(state,1)
            assert after[w-1]>=c
            use=keep and after[w-1]==c
            move(1,w+int(use))
            if use:
                return

    def reset(stem,a,goal):
        """Cut at the distinguished address. The new head is goal[0] in context."""
        m=len(stem)+1
        assert state[:-1]==stem
        old=state[-1]
        s=control(old)
        assert old[s-1]==a
        # Remove the inherited part, keeping the follower obtained by the
        # last lowering. In the padded case the first move can suffice.
        desired=old[:s-1]+(0,)*(h-s+1)
        reduce_to(desired,True)
        assert len(state)==m+1 and state[:-1]==stem+(desired,)
        cap=same(m,r+1,h)
        assert state[-1][:r+1]==cap[:r+1]
        if state[-1]!=cap:
            reduce_to(cap,False)
        go(state[:-1],m,goal)

    def go(p,a,s):
        n=len(s)
        assert state==starter(p,a,r)
        if n==1:
            trim(len(p))
            return
        if a<len(p):
            move(n-2,len(p)+n-1)
        elif control(p[a-1])<=r:
            move(n-1,len(p)+n-1)
        else:
            reset(p,a,diagonal(r,n-1))
        old=diagonal(r,n)
        assert state==place(p,a,old)
        steps=standard_path(s)
        assert steps is not None
        for k,drops in steps:
            y=replay(old,[(k,drops)])
            m=control(old[-1])
            if (k and old[-1][m-1]==1
                    and (a<len(p) or control(p[a-1])>=m)):
                i=len(old)-1
                rest=sub(y,i,len(y))
                assert 0<len(rest)<n
                if verify:
                    assert standard(rest)
                reset(state[:-1],a,rest)
            else:
                move(k,len(p)+len(y)-1)
            old=y
            if verify:
                assert state==place(p,a,old)
        assert old==s

    go(prefix,a,t)
    assert state==place(prefix,a,t)
    if verify:
        assert replay(start,path)==state
        assert compressed_path(state,start,count=False) is not None
    return state,path


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('prefix',help='absolute parent columns separated by spaces')
    p.add_argument('address',type=int)
    p.add_argument('continuation',help='r-row table including the initial root')
    a=p.parse_args()
    u,s=parse(a.prefix),parse(a.continuation)
    goal,path=construct(u,a.address,s)
    print('start',fmt(starter(u,a.address,len(s[0]))))
    print('end',fmt(goal))
    print('moves (index, drops)',path)
