"""Rank identities for an active prefix of a BM4 tree, in absolute addresses."""
from __future__ import annotations
from parents import Row, validate, control, chain, depths, natural, standard, expand
from ordinary_order import canonical


def add_before(p: Row,b: int,e: int):
    """Insert [b,e] before b, subsequent references keep pointing to the old copy."""
    gap=e-b+1
    return p[:e]+tuple(tuple(y+gap if y>=b else y for y in c) for c in p[b-1:])


def repeat(p: Row,b: int,e: int):
    if not 1<=b<=e<len(p) or p[e][0]<b or natural(depths(p))!=p:
        raise ValueError('an ordinary subtree prefix and an entry into it are required')
    if b!=e and b not in chain(p,e,0):
        raise ValueError('e is not in the first-row tree of b')
    return add_before(p,b,e)


def unrepeat(p: Row,b: int,e: int):
    """Inverse at a given first copy. Inputs already known to be ordinary."""
    d=e-b+1
    if not 1<=b<=e or e+d>=len(p) or p[e+d][0]<b+d:
        return None
    if b!=e and b not in chain(p,e,0):
        return None
    q=p[:b-1]+tuple(tuple(y-d if y>=b+d else y for y in c) for c in p[e:])
    if add_before(q,b,e)==p and natural(depths(q))==q:
        return q
    return None


def last_high(last,b,d):
    """Last direct occurrence includes a row strictly above d."""
    return bool(last and b in last[d:])


def bypass(p: Row,a: int):
    """Delete b=a+1 and send all its incoming edges to a, checking section 2."""
    if not 1<=a<len(p):
        return None
    b=a+1
    d=p[a].count(a)
    if not d or p[a][:d]!=(a,)*d or p[a-1][d:]!=p[a][d:]:
        return None
    last=None
    for c in p[b:]:
        if a in c:
            return None
        if b in c:
            last=c
    if not last_high(last,b,d):
        return None
    q=p[:a]+tuple(tuple(y-int(y>=b) for y in c) for c in p[b:])
    try:
        validate(q)
    except ValueError:
        return None
    return q


def check_bypass_cut(p: Row,a: int,k: int):
    """The terminal instance. If the top control lies earlier, keep a spare copy."""
    from parents import covers
    q=bypass(p,a)
    b=a+1
    d=p[a].count(a)
    assert q is not None and last_high(p[-1],b,d)
    v=p[-1][control(p[-1])-1]
    if v==b:
        pos=tuple(range(1,a+1))+tuple(range(len(q),len(expand(q,k+1))+1))
        assert covers(expand(p,k),expand(q,k+1),pos)
    else:
        assert v<a
        t=expand(p,k+1)
        for j in range(k,-1,-1):
            if j==k:
                last=a+(k+1)*(len(p)-v)
                # Spare copy already uses the shorter shape.
                t=t[:last]+tuple(tuple(y-int(y>last) for y in c) for c in t[last+1:])
            assert t[:len(expand(p,j))]==expand(p,j)
            t=bypass(t,a+j*(len(p)-v))
            assert t is not None
        assert t==expand(q,k+1)
    return True


def open_bypass(p: Row,a: int):
    """Allow later references to a outside the branch, and one terminal cut."""
    b=a+1
    if not 1<=a<len(p)-1:
        return None
    d=p[a].count(a)
    if not d or p[a][:d]!=(a,)*d or p[a-1][d:]!=p[a][d:]:
        return None
    last=None
    for e in range(b+1,len(p)+1):
        c=p[e-1]
        cut=a in c
        if cut:
            if b in c or control(c)>d+1 or c.count(a)!=1 or c[control(c)-1]!=a:
                break
        elif b in c:
            last=c
        if (last_high(last,b,d)
                and not any(a<y<=e or y==a and j>d+1
                            for x in p[e:] for j,y in enumerate(x,1))):
            q=p[:a]+tuple(tuple(y-int(y>=b) for y in x) for x in p[b:])
            if natural(depths(q))==q:
                return e,cut,q
        if cut:
            break
    return None


def check_open_bypass(p: Row,a: int,k: int):
    e,cut,q=open_bypass(p,a)
    if cut:
        work=expand(p[:e],k)
        for j in range(k,-1,-1):
            work=bypass(work,a+j*(e-a))
            assert work is not None
        assert work==expand(q[:e-1],k)
    else:
        assert bypass(p[:e],a)==q[:e-1]
    return True


def roll_once(p: Row):
    """Unfold one fundamental-sequence period before the last column."""
    if not p or not control(p[-1]):
        raise ValueError('positive control required')
    u=p[-1][control(p[-1])-1]
    width=len(p)-u
    return expand(p,1)+(tuple(y+width if y>=u else y for y in p[-1]),)


def same(x: int,d: int,h: int):
    return (x,)*d+(0,)*(h-d)


def tail(c: int,a: int,d: int,h: int):
    return (c,)*(d-1)+(a,)+(0,)*(h-d)


def groups(a: int,d: int,heights,h: int,*,outer=False):
    result=[]
    R=tuple(heights)
    for i,r in enumerate(R,1):
        v=a+len(result)+1
        parent=a-1 if outer and i==len(R) else a
        result.extend((same(a,r,h),tail(v,parent,d,h)))
    return tuple(result)


def family(d,heights,h=None,*,outer=False):
    """The input of (4) and its standard form. The root has address 1."""
    R=tuple(heights)
    if not R or d<2 or min(R)<=d:
        raise ValueError('expected 2 <= d < each peak')
    if h is None:
        h=max(R)
    if h<max(R):
        raise ValueError('a peak exceeds the table height')
    root=(same(0,0,h),)
    p=root+(same(1,d,h),)+groups(2,d,R,h,outer=outer)
    keep=[]
    for r in R:
        while keep and keep[-1]<r:
            keep.pop()
        keep.append(r)
    q=root+groups(1,d,keep,h)
    if not outer:
        q+=(same(1,d,h),)+groups(len(q)+1,d,keep,h)
    return p,q


def identify(p: Row):
    if len(p)<4 or len(p)%2 or any(p[0]):
        return None
    d=control(p[1])
    R=tuple(control(c) for c in p[2::2])
    if d<2 or min(R)<=d:
        return None
    raw,q=family(d,R,len(p[0]),outer=p[-1][d-1]==1)
    if p!=raw:
        raw,q=raised_family(d,R,len(p[0]))
        if p!=raw:
            return None
    assert canonical(q) and standard(q)
    return q


def contract(p: Row,a: int):
    """Apply the extended (2) at position a in a longer parent table."""
    if not 1<=a<len(p)-2:
        return None
    h=len(p[0])
    d=control(p[a])
    if d<2 or d>=h or control(p[a-1])>d or p[a]!=same(a,d,h):
        return None
    b=a+1
    i=b
    while i+1<len(p):
        r=control(p[i])
        if r<=d or p[i]!=same(b,r,h):
            return None
        i+=2
        if p[i-1]==tail(i-1,a,d,h):
            break
        if p[i-1]!=tail(i-1,b,d,h):
            return None
    else:
        return None
    if any(any(a<y<=i or y==a and j>d for j,y in enumerate(c,1)) for c in p[i:]):
        return None
    return p[:a]+tuple(tuple(y-int(y>=b) for y in c) for c in p[b:])


def verify_family(d,R,k):
    """Check both finite transformations for the sorted case at a chosen k."""
    R=tuple(R)
    if any(x<y for x,y in zip(R,R[1:])) or k<1:
        raise ValueError('nonincreasing heights and positive k required')
    p,q=family(d,R,outer=True)
    t=expand(p,k)
    width=len(p)-1
    for i in reversed(range(k+1)):
        t=bypass(t,1+width*i)
        assert t is not None
    assert t==expand(q,k)
    p,q=family(d,R)
    s=expand(p,k)
    t=repeat(s,2,len(p))
    assert contract(t,1)==expand(q,k)
    return True

def shortenings(p: Row):
    """Known ordinary input; every returned table is strictly shorter."""
    n=len(p)
    for a in range(1,n-1):
        z=open_bypass(p,a)
        if z:
            yield z[2],'open-bypass'
        for fn in (bypass,contract):
            q=fn(p,a)
            if q is not None and (not z or q!=z[2]):
                yield q,fn.__name__
    for i in range(1,n):
        for e in range(i,(n+i-1)//2+1):
            q=unrepeat(p,i,e)
            if q:
                yield q,'unrepeat'


def insertions(p: Row):
    """Shorten just the duplicate, leaving later edges on their original targets."""
    for i in range(2,len(p)-1):
        a=i-1
        d=control(p[i-1])
        if d<2 or p[i-1]!=same(a,d,len(p[0])) or control(p[a-1])>d:
            continue
        for e in range(i+2,len(p),2):
            if p[e-1][d-1]!=a or p[e][0]<i or i not in chain(p,e,0):
                continue
            z=contract(add_before(p,i,e),a)
            if z is not None:
                yield z,'duplicate-contract'


def attach_root(s: Row,tail: Row,first=2):
    """Insert s[1:] after root 1 without touching references to that root."""
    k=len(s)+1-first
    assert all(not (1<y<first) for c in tail for y in c)
    return s+tuple(tuple(y+k if y>1 else y for y in c) for c in tail)


def active_prefixes(p: Row,solve):
    """Use only a root of height <=2 for references from the retained branch."""
    if len(p)<3 or any(not c[0] for c in p[1:]):
        return
    # Last direct child of the root before the next input column.
    b=0
    for i in range(2,len(p)+1):
        if p[i-1][0]==1:
            b=i
        if i==len(p) or not b or any(1 in c[2:] for c in p[b-1:]):
            continue
        if p[i][0]>=b:
            first=b
            tail=p[b-1:]
        elif p[i][0]==1:
            first=i+1
            tail=p[i:]
        else:
            continue
        s=solve(p[:i])
        if s and not any(not c[0] for c in s[1:]):
            q=attach_root(s,tail,first)
            if q!=p and canonical(q):
                yield q,'active-root'

def raised_family(d,heights,h=None):
    """Raise the outer return by one row. Implements (5)."""
    R=tuple(heights)
    p,q=family(d,R,h,outer=True)
    width=len(p[0])
    y=p[-1][:d]+(1,)+(0,)*(width-d-1)
    return p[:-1]+(y,),q+(same(1,d+1,width),)


def raised_upper(d,heights,k,h=None):
    """A standard upper cover for the k-th child, strictly below the answer."""
    R=tuple(heights)
    if any(x<y for x,y in zip(R,R[1:])) or k<0:
        raise ValueError('expected nonincreasing heights, k >= 0')
    p,q=raised_family(d,R,h)
    h=len(p[0])
    out=[p[0]]
    pos=[]
    for i in range(k+1):
        a=len(out)
        v=a
        pos.append(a)
        for _ in range(2*(k-i)+1):
            out.extend(groups(v,d,R,h))
            out.append(same(v,d,h))
            v=len(out)
        pos.append(v)
        out.extend(groups(v,d,R,h)[:-1])
        pos.extend(range(v+1,len(out)+1))
        if i<k:
            out.append(tail(len(out),a,d,h))
    return tuple(out),tuple(pos)


def raised_lower(d,heights,k,h=None):
    """Transform the (k+1)-st child to a cover of the answer's k-th child."""
    R=tuple(heights)
    p,_=raised_family(d,R,h)
    if any(x<y for x,y in zip(R,R[1:])) or k<0:
        raise ValueError('expected nonincreasing heights, k >= 0')
    g=len(p)-1
    z=expand(p,k+1)
    for i in range(k,-1,-1):
        a=1+i*g
        z=contract(repeat(z,a+1,a+g),a)
        assert z is not None
    pos=tuple(1+i*(2*g-1)+j for i in range(k+1) for j in range(g))
    return z,pos


def verify_raised(d,heights,k,h=None):
    from parents import covers
    R=tuple(heights)
    p,q=raised_family(d,R,h)
    upper,f=raised_upper(d,R,k,h)
    lower,g=raised_lower(d,R,k,h)
    assert natural(depths(p))==p and canonical(q) and standard(q)
    assert covers(expand(p,k),upper,f) and canonical(upper) and standard(upper) and upper<q
    assert covers(expand(q,k),lower,g)
    return True
