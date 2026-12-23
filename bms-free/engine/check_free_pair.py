"""All flat two-row tables up to a given width, with first-colour tests."""
from collections import Counter
from sys import argv
from pathlib import Path
from check_free_stable import tables2
from free_pair import *
from free_activity import last
from free_bms import matrix_text,marked
from free_solver import normalize,simple_red
from free_critical import events
from arithmetic import next_epsilon
from parents import standard


def run(size,write=None):
    c=Counter()
    missing=[]
    for k in range(2,size+1):
        for i,p in enumerate(tables2(k)):
            c['tested']+=1
            edge=boundary(p)
            c['stable' if not edge else 'critical' if edge[1]==BASE else 'late']+=1
            y=red(p)
            assert y and standard(y)
            if len(p)>2:
                x=red(p[:-1])
                assert x<=y and (x<y)==(last(p)==k)
                if p[-1]==(1,1):assert y==next_epsilon(x,2)
            t=solve(p)
            if t:
                c['total']+=1
                assert t==y
            if marked(p) or i%41==0 or write and not t or k<=5:
                v=normalize(p,budget=0)
                if not v:
                    if t:raise AssertionError(p)
                    if write:missing.append(matrix_text(p))
                    continue
                c['cross']+=1
                assert y<=v.answer<=red(fill(p,2)),(p,y,v)
                if a:=simple_red(p,v.answer):
                    assert a==y,(p,y,a,v)
                    c['cross X']+=1
                if t:assert t==v.answer
        print(k,c,len(missing),flush=True)
    if size>=6:assert c['tested']>=123592
    if write:Path(write).write_text('\n'.join(missing),encoding='utf-8')
    print('OK',c,len(missing))


if __name__=='__main__':
    run(int(argv[1]) if len(argv)>1 else 6,argv[2] if len(argv)>2 else None)
