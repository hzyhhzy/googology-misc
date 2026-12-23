"""Safe local relabelling of rows, with a finite certificate for all copies.

A tag (i,r) denotes a positive cell of the original input. A vertex label
is the identity of the old block cell from which it was copied, even at
seams. Propagate possible tags and threshold comparisons on these labels.
"""
from __future__ import annotations
from dataclasses import dataclass
from free_bms import *


@dataclass
class RowMap:
    source: Row
    possible: list[set[tuple[int,int]]]
    order: set[tuple[tuple[int,int],tuple[int,int],int]]
    rows: dict[tuple[int,int],int]

    def certificate(self):
        """JSON-compatible data for FreeRowProbe.lean."""
        p = self.source
        edges = [(i,(r,(self.rows[j,r],p[j-1][r-1]))) for i,group in enumerate(self.possible)
                 for j,r in sorted(group)]
        d = [[self.rows.get((i,r),0) for r in range(1,len(c)+1)] for i,c in enumerate(p,1)]
        return p,(self.result(),(d,edges))

    def result(self, *, trim=False) -> Row:
        if not self.source:
            return ()
        h = max(self.rows.values(),default=1) if trim else len(self.source[0])
        out = [[0]*h for c in self.source]
        for (i,r),s in self.rows.items():
            assert out[i-1][s-1]==0
            out[i-1][s-1] = self.source[i-1][r-1]
        return tuple(tuple(c) for c in out)


def schedule(p: Row) -> RowMap:
    """Compute the least solution of a sufficient set of row inequalities."""
    validate(p)
    loc = [set()] + [{(i,r) for r,x in enumerate(c,1) if x} for i,c in enumerate(p,1)]
    weight = {e:1 for group in loc for e in group}
    ptr = {(i,r):p[i-1][r-1] for i,r in weight}
    order = set()
    for group in loc:
        a = sorted(group)
        order.update((x,y,1) for x,y in zip(a,a[1:]))
    changed = True
    while changed:
        changed = False
        for group in loc:
            pairs = tuple(group)
            for e in pairs:
                dst = loc[ptr[e]]
                k = len(dst)
                dst.update(x for x in pairs if x[1]<e[1])
                changed |= len(dst)!=k
    for e,target in ptr.items():
        for x in loc[target]:
            order.add((x,e,1) if x[1]<e[1] else (e,x,0))
    changed = True
    while changed:
        changed=False
        for e,x,d in order:
            n=weight[e]+d
            if n>weight[x]:
                weight[x]=n
                assert n<=x[1]
                changed=True
    return RowMap(p,loc,order,weight)


def compress(p: Row) -> Row:
    return schedule(p).result()


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    args=cli.parse_args()
    try:
        p=parse(' '.join(args.columns))
        print(matrix_text(compress(p)))
    except ValueError as err:
        cli.error(str(err))
