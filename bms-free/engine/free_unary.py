"""All backwards tables with at most one nonzero address in each column.

Rows may have arbitrary gaps, edges can cross, and a higher row can
point to a column with an entirely unrelated lower row.
"""
from __future__ import annotations
from free_bms import Row, validate, parse, matrix_text
from free_words import atom, scan, length, Word, EMPTY

ROOT = (0,0)


def unary(p: Row) -> bool:
    return all(sum(x>0 for x in c) <= 1 for c in p)


def relative_word(p: Row, start: int = 1) -> Word:
    """Leave parents strictly before start open as letters (address,row)."""
    validate(p)
    if not 1 <= start <= len(p)+1 or not unary(p):
        raise ValueError('expected a unary table and a valid cut')
    w = EMPTY
    for i in range(len(p),start-1,-1):
        token = next(((x,r) for r,x in enumerate(p[i-1],1) if x), ROOT)
        def action(t):
            if t[0] != i:
                return 0
            return 1 if t[1] <= token[1] else -1
        w,_ = scan(w,atom(token),atom(ROOT),action)
    return w


def normalize(p: Row) -> Row:
    if not p:
        return ()
    w = relative_word(p)
    assert w.letters == frozenset((ROOT,))
    return tuple((x,)+(0,)*(len(p[0])-1) for (x,) in length(w))


if __name__ == '__main__':
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    a = cli.parse_args()
    try:
        print(matrix_text(normalize(parse(' '.join(a.columns)))))
    except ValueError as err:
        cli.error(str(err))
