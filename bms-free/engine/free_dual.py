"""Two-row normal forms with every high parent in {0,1,2}.

No assumption on width or the low parents. See free-dual.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from arithmetic import log_head
from free_bms import Row,parse,validate,matrix_text
from free_activity import last
from free_fan_length import State,ONE
from free_pair import red,flat
from free_flow_length import active
from free_absorb import passive
from free_single_length import solve as single
from free_separate import solve as separate
from parents import standard


@lru_cache(16384)
def state(p: Row):
    if not p or len(p[0])!=2:return
    if p==ONE:return State(ONE,ONE,())
    if not flat(p,2):return
    # Before the first later low return, the only possible low exit
    # is on the head of the second layer.
    if not any(f==1 for f,g in p[2:]):
        if p[1][0]:
            a=single(p)
            assert a
            return a
        n=separate(p)
        assert n and standard(n)
        return State(n,ONE,())
    r=last(p)
    if r<len(p):
        a=state(p[:r])
        n=passive(p,2,ONE,lambda _:a.n)
        assert n and standard(n)
        return State(n,a.x,a.gamma)
    y=red(p)
    m=state(p[:-1])
    n=active(p,2,ONE,m.n)
    assert y>m.x and n>m.n and y<=n and standard(n),(p,m,n,y)
    return State(n,y,log_head(n))


def solve(p: Row):
    validate(p)
    if not p:return ()
    if a:=state(p):return a.n


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--state',action='store_true')
    args=cli.parse_args()
    try:
        p=parse(' '.join(args.columns))
        n=solve(p)
        if n is None:
            print('OUTSIDE')
        elif args.state and p:
            v=state(p)
            for k,a in zip(('N','X','gamma'),v):
                print(k,matrix_text(a) if a else '0')
        else:
            print(matrix_text(n))
    except ValueError as err:
        cli.error(str(err))
