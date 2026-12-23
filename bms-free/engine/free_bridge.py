"""Two-row bounds at a high edge whose lower slot is empty."""
from __future__ import annotations
from free_bms import Row


def interval(p: Row):
    """Return a direct lower table and a table with the reset replaced by a low edge."""
    if not p or len(p[0])!=2:
        return
    targets={y for x,y in p if y}
    low=list(p)
    high=list(p)
    found=False
    for i,(a,b) in enumerate(p,1):
        if not a and b and i not in targets and not p[b-1][1]:
            low[i-1]=(0,0)
            high[i-1]=(b,0)
            found=True
    if found:
        return tuple(low),tuple(high)


def bridge(p: Row):
    """Fill a zero before a return to it across one root-low instruction."""
    if not p or len(p[0])!=2:
        return p
    a=list(p)
    for i in range(1,len(p)-2):
        if p[i:i+3]==((0,0),(1,0),(i+1,1)):
            a[i]=(1,0)
    return tuple(a)


def diagonal_limit(p: Row) -> bool:
    """The children lie below the three-column diagonal and dominate its terms."""
    if len(p)<4 or p[-1]!=(2,2) or p[1] not in ((0,1),(1,1)):
        return False
    if not all(g<=1 for _,g in p[1:-1]):
        return False
    return (p[1]==(1,1) or p[2]==(1,1)
            or p[2]==(1,0) and (len(p)==4 or p[3]==(2,1)))
