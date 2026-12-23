"""Ordinary numerical BM4. Example: python ordinary.py "()(1)(2,1)"

Numbers in this module are the actual entries of the matrix. Other modules in
this directory normally take absolute parent addresses. Explicit conversions
are to_parents and depths.
"""
from __future__ import annotations
from parents import Row, depths, natural, expand, matrix_text as fmt, parse, control, standard


def to_parents(a: Row):
    h=len(a[0]) if a else 1
    if not h or any(len(c)!=h or any(type(x) is not int or x<0 for x in c) for c in a):
        raise ValueError('expected columns of the same positive height over the naturals')
    p=natural(a)
    for i,(c,d) in enumerate(zip(a,depths(p)),1):
        for r,(x,y) in enumerate(zip(c,d),1):
            if x!=y:
                u=p[i-1][r-1]
                why=f'parent column {u} has value {a[u-1][r-1]}' if u else 'no parent'
                raise ValueError(f'invalid column {i}, row {r}: got {x}, expected {y} ({why})')
    return p


def admissible(a: Row):
    try:
        to_parents(a)
        return True
    except ValueError:
        return False


def parent_tables(h,n,prefix=()):
    """Enumerate exactly the ordinary BM4 inputs as marked-parent tables."""
    if h<1 or len(prefix)>n:
        raise ValueError('bad shape')
    if len(prefix)==n:
        yield prefix
        return
    def extend(c):
        r=len(c)
        yield from parent_tables(h,n,prefix+(c+(0,)*(h-r),))
        if r<h:
            b=len(prefix) if not c else c[-1]
            while b:
                yield from extend(c+(b,))
                b=prefix[b-1][r]
    yield from extend(())


def matrices(h,n):
    for p in parent_tables(h,n):
        yield depths(p)


def basic(a: Row,k: int):
    """BM4 by numeric shifts. Does not call the parent-address expansion."""
    if not a or k<0:
        raise ValueError('need a nonempty table and a nonnegative index')
    p=to_parents(a)
    m=control(a[-1])
    if not m:
        return a[:-1]
    h=len(a[0])
    u=p[-1][m-1]
    offsets=[]
    for i in range(u,len(a)):
        row=[]
        for j in range(h):
            x=i
            while x>u:
                x=p[x-1][j]
            row.append(a[-1][j]-a[u-1][j] if j<m-1 and x==u else 0)
        offsets.append(tuple(row))
    return a[:-1]+tuple(tuple(x+l*y for x,y in zip(c,d))
                         for l in range(1,k+1) for c,d in zip(a[u-1:-1],offsets))


def track(a: Row,r: int,v: int | None=None):
    """Project the row-r chain of v onto rows strictly above r. One-based indices."""
    p=to_parents(a)
    if not a or not 1<=r<len(a[0]):
        raise ValueError('want 1 <= r < height')
    if v is None:
        v=len(a)
    if not 1<=v<=len(a):
        raise ValueError('bad vertex')
    seq=[]
    while v:
        seq.append(a[v-1][r:])
        v=p[v-1][r-1]
    return tuple(reversed(seq))


def projection(a: Row,r: int,k: int):
    """Corresponding endpoint in a[k], and the expanded lower-height chain."""
    p=to_parents(a)
    m=control(a[-1])
    if not 1<=r<m:
        raise ValueError('the control row must be higher than the projected row')
    u=p[-1][m-1]
    v=p[-1][r-1]+k*(len(a)-u)
    b=basic(track(a,r),k)
    assert track(basic(a,k),r,v)==b
    return v,b


def normalize(a: Row,solver=None):
    """Ordinary numerical input and output. An explicit solver overrides the default."""
    p=to_parents(a)
    if solver is None:
        from ordinary_chain import parse_chain
        from ordinary_total import normalize as general
        rising=parse_chain(p)
        return depths(rising.materialize() if rising else general(p))
    y=solver.normalize(p)
    if y is not None:
        assert standard(y) and to_parents(depths(y))==y
        return depths(y)
    return None


def trace(p: Row,*,parents=False):
    """Display certificates in the user's input convention and return addresses."""
    import ordinary_cells as cells
    import ordinary_paths as paths
    from arithmetic import ordinal_sum
    from ordinary_chain import parse_chain
    def step(rule,table):
        print(' ',rule,fmt(depths(table)))
        if parents:print('   parents',fmt(table))
    out=[]
    for i,item in enumerate(cells.describe(p),1):
        print('tree',i,'input',fmt(depths(item.source)))
        rising=parse_chain(item.source)
        if rising:
            print('  rising-chain',rising.ds[1:],'counts',rising.b,
                  'splits',tuple(j for j in range(1,rising.t) if rising.split(j)))
            q=rising.materialize()
            step('result',q)
            out.append(q)
            continue
        q=item.result()
        if q is not None:
            d=item.cell
            print('  row runs',','.join(map(str,item.runs)),'in',
                  ','.join(str(x)+('+' if f else '') for x,f in zip(d.lengths,d.free)))
            for label,r in item.path():step(label,r)
        else:
            more=paths.search(item.source,extended=True,nodes=50,promotions=3)
            if more is None:
                from original_solver import OriginalSolver
                s=OriginalSolver()
                q=s.scalar(item.source)
                if q is None:return None
                if item.source in s.extended:
                    for label,r in s.extended[item.source].trace():step(label,r)
                else:
                    step(s.reasons[item.source],q)
            else:
                q=item.source
                for label,q in more:step(label,q)
        out.append(q)
    result=ordinal_sum(out)
    assert standard(result) and natural(depths(result))==result
    return result


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns',nargs='+')
    action=p.add_mutually_exclusive_group()
    action.add_argument('--expand',type=int)
    action.add_argument('--bound',action='store_true',help='input-dependent proved upper bound, no normalization')
    action.add_argument('--width',action='store_true',help='print only the width of the normal form')
    action.add_argument('--column',type=int,help='query one numerical output column, numbered from one')
    p.add_argument('--parents',action='store_true')
    p.add_argument('--compare-omega',action='store_true',help='compare with 000 111 110 221 200 (padded)')
    p.add_argument('--compare-pair',action='store_true',help='compare with Z [1]_h [1]_h')
    action.add_argument('--trace',action='store_true',help='show row ranges and successive rewrites if available')
    p.add_argument('--method',choices=('auto','general','reference','sparse','rules'),default='auto',
                   help='auto uses chain formulas or the general algorithm; reference and sparse disable both speedups; rules is the older partial solver')
    p.add_argument('--verify',action='store_true',help='replay general rewrite comparisons and check invariants')
    p.add_argument('--show',action='store_true',help='print the method of the solver')
    args=p.parse_args()
    try:
        a=parse(' '.join(args.columns))
        b=to_parents(a)
        if args.expand is not None and args.expand<0:
            raise ValueError('use a nonnegative expansion index')
    except ValueError as error:
        p.error(str(error))
    if args.compare_omega:
        from ordinary_blocks import omega_compare
        print('comparison',{-1:'<',0:'=',1:'>'}[omega_compare(b)])
    if args.compare_pair:
        from private_peaks import compare
        print('two peaks',{-1:'<',0:'=',1:'>',None:'?'}[compare(b)])
    if args.parents:
        print('parents',fmt(b))
    if args.bound:
        from ordinary_total import width_bound
        print(width_bound(b,sparse=args.method!='reference'))
        raise SystemExit
    if args.expand is not None:
        y=basic(a,args.expand)
        assert to_parents(y)==expand(b,args.expand)
        print(fmt(y))
        raise SystemExit
    from ordinary_chain import parse_chain
    rising=parse_chain(b) if args.method=='auto' else None
    if rising:
        width=rising.width
        method='rising-chain'
        if args.verify:assert rising.replay()
        if args.trace:
            print('rising-chain',rising.ds[1:],'counts',rising.b,
                  'splits',tuple(j for j in range(1,rising.t) if rising.split(j)))
        if not args.width and args.column is None:q=rising.materialize()
    elif args.method=='rules':
        from original_solver import OriginalSolver
        solver=OriginalSolver()
        q=trace(b,parents=args.parents) if args.trace else solver.normalize(b)
        if q is None:
            print('UNKNOWN')
            raise SystemExit
        method=solver.reasons.get(b,'rules')
        width=len(q)
    else:
        from ordinary_total import normalize as general
        ref=args.method in ('reference','sparse')
        q=general(b,trace=args.trace,check=args.verify,
                  quick=0 if ref else None,jump=not ref,sparse=args.method=='sparse')
        width=len(q)
        method=args.method if ref else 'general'
    if args.show:print('rule',method)
    if args.width:
        print(width)
    elif args.column is not None:
        if not 1<=args.column<=width:p.error(f'use a column from 1 to {width}')
        if args.parents:
            x=rising.column(args.column) if rising else q[args.column-1]
            print('parent column',fmt((x,)))
        x=rising.column(args.column,numeric=True) if rising else depths(q)[args.column-1]
        print(fmt((x,)))
    else:
        if args.parents:print('normal parents',fmt(q))
        print(fmt(depths(q)))
