"""A three-row limit with no new occurrences of the first low colour."""
from __future__ import annotations
from arithmetic import next_epsilon
from free_bms import Row,turn,fmt,parse,validate


def admissible(p: Row,a: int):
    """A[-1] is the sole middle-row destination of the suffix."""
    if not p or len(p[0])!=3 or not 1<a<=len(p):
        return False
    if p[a-1][1:]!=(0,1) or any(g==1 for f,g,h in p[:a]):
        return False
    for f,g,h in p[a:]:
        if h>1 or g not in (0,a) or (g and f) or 0<f<=a:
            return False
    return True


def orient(p: Row):
    a=len(p)-1
    if a>1 and p[-1]==(0,a,a) and p[-2][1:]==(0,1):
        return turn(p)
    return p


def split(p: Row):
    p=orient(p)
    if not p or len(p[0])!=3 or len(p)<4:
        return
    f,g,b=p[-1]
    a=b-1
    if not (b>2 and p[b-1] in ((0,a,1),(0,0,1)) and admissible(p[:-1],a)):
        return
    if (f,g)==(0,b):
        # After the cut every new link can be moved down to the low row.
        return a
    if not g and f>=b:
        j=f
        while j>b:
            j=p[j-1][0]
        if j==b:
            return a


def selected(p: Row,a: int):
    """Move just the middle links to previous copies of the suffix."""
    return tuple((g,0,h) if g>a else (f,g,h) for f,g,h in p)


def routes(p: Row,read,red):
    if not (a:=split(p)):
        return
    q=p[:a]
    if n:=read(q):
        x=red(q,n)
        if not x:
            # A small total only determines the next epsilon below epsilon-zero.
            e=next_epsilon(q[:1],3)
            if n<e:
                yield e,None,a
            return
        y=next_epsilon(x,3)
        if n<y:
            yield y,x,a


if __name__=='__main__':
    from free_solver import normalize,simple_red
    from sys import argv
    p=parse(" ".join(argv[1:]))
    validate(p)
    def read(q):
        z=normalize(q)
        return z.answer if z else None
    v=next(routes(p,read,simple_red),None)
    print(fmt(v[0]) if v else 'OUTSIDE')
