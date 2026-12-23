"""Translate a class of three-row tables to marked ones.

A K followed by a C aimed at the K becomes G K_G D_{K_G}.
Other C's become D's. See free-shield.zh-CN.md for the fixed point argument.
"""
from __future__ import annotations
from free_bms import Row,validate,parse,fmt,marked


O=(0,0,0)
G=(1,1,0)
K=(1,1,1)


def translate(p: Row) -> Row | None:
    """Nonempty valid three-row input. Handles the infinite period as well."""
    if not p or p[0]!=O:
        return
    q=[O]
    addr=[0,1]
    targets={c[0] for c in p}
    i=2
    while i<=len(p):
        f,g,h=c=p[i-1]
        if not f:
            return
        r=len(q)+1
        addr.append(r)
        if c==K:
            if i==len(p):
                return
            u=p[i]
            if i+1==len(p) and u==(i,0,i):
                # From term 2 on we get a D aimed at the protected G,
                # followed by a chain of D's aimed at their predecessor.
                q.extend((G,(r,r,r),(r+1,1,0),(r,1,0),(r+3,r+3,0)))
                break
            if u!=(i,0,1):
                return
            q.extend((G,(r,r,r),(r+1,1,0)))
            if i+1 in targets:
                # Repeat the partner first. Incoming edges go to the original.
                q.append((r,1,0))
            addr.append(len(q))
            i+=1
        elif c==G:
            q.append(G)
        elif not g and h<=1:
            q.append((addr[f],h,0))
        else:
            return
        i+=1
    ans=tuple(q)
    assert marked(ans)
    return ans


if __name__=='__main__':
    from sys import argv
    from marked_fast import solve
    p=parse(' '.join(argv[1:]))
    validate(p)
    if q:=translate(p):
        print(fmt(q))
        print(fmt(solve(q).answer))
    else:
        print("OUTSIDE")
