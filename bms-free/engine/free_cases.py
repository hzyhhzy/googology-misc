"""Enumerate all inputs of a fixed shape, optionally saving a reproducible index."""
from __future__ import annotations
from argparse import ArgumentParser
import json
from math import factorial
from pathlib import Path

from free_bms import tables,validate,marked,fmt,parse
from free_solver import normalize,marked_nf
from parents import standard


def records(height: int,width: int,budget: int):
    found={}
    seen=set()
    gap=[]
    via_marked=0
    for p in tables(height,width):
        assert validate(p)==height
        s=fmt(p)
        assert parse(s)==p and s not in found
        v=normalize(p,budget=budget)
        if not v:
            gap.append(s)
            found[s]=None
            continue
        a=v.answer
        assert standard(a) and validate(a)==height
        assert parse(fmt(a))==a
        if marked(p):
            assert a==marked_nf(p)
            via_marked+=1
        if a not in seen:
            assert marked_nf(a)==a
            seen.add(a)
        found[s]=[fmt(a),list(v.proof)]
    assert len(found)==factorial(width)**height
    print(f'{height} x {width}: {len(found)-len(gap)}/{len(found)}, '
          f'{via_marked} marked, {len(seen)} distinct answers, {len(gap)} unknown',flush=True)
    if gap and len(gap)<=50:
        print('\n'.join(gap))
    return found


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('height',type=int)
    cli.add_argument('width',type=int)
    cli.add_argument('--budget',type=int,default=3)
    cli.add_argument('--all',action='store_true',help='require complete coverage')
    cli.add_argument('--out',type=Path,help='write a sorted input -> [normal form, route] JSON object')
    a=cli.parse_args()
    if a.width<=0 or a.height<=0:
        cli.error('positive shape required')
    cases=records(a.height,a.width,a.budget)
    if a.all:
        assert all(cases.values())
    if a.out:
        lines=[f'  {json.dumps(p)}: {json.dumps(v)}' for p,v in cases.items()]
        raw='{\n'+',\n'.join(lines)+'\n}\n'
        assert json.loads(raw)==cases
        a.out.write_bytes(raw.encode('utf-8'))
        assert json.loads(a.out.read_bytes())==cases
