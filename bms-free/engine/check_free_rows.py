"""Send finite row schedules to Lean's executable pass predicate."""
from free_rows import schedule
from free_bms import *
import sys
import json
from pathlib import Path
from random import Random
sys.path.insert(0,str(Path(__file__).with_name("free-lean")))
import build


def cases():
    for h,n in [(1,5),(2,5),(3,4),(4,3)]:
        yield from tables(h,n)
    rng=Random(77234)
    for _ in range(120):
        h,n=rng.randint(2,5),rng.randint(2,8)
        yield tuple(tuple(rng.randrange(i) for _ in range(h)) for i in range(1,n+1))


def check():
    lines=[]
    wanted=[]
    reduced=ordinary=0
    for p in cases():
        s=schedule(p)
        q=s.result()
        if p!=q:
            reduced+=1
        if not marked(p) and marked(q):
            ordinary+=1
        data=s.certificate()
        lines.append(json.dumps(data)+'\n')
        wanted.append('true')
        if len(wanted)%37==0 and s.rows:
            i,r=next(iter(s.rows))
            data[1][1][0][i-1][r-1]=0
            lines.append(json.dumps(data)+'\n')
            wanted.append('false')
    for i in range(0,len(lines),7500):
        got=build.run('RowProbe',''.join(lines[i:i+7500]))
        for s,a,b in zip(lines[i:i+7500],got,wanted[i:i+7500],strict=True):
            if a!=b:
                raise ValueError((s,a,b))
    print('OK',wanted.count("true"),'certificates,',wanted.count("false"),
          'rejected corruptions,',reduced,'changed,',ordinary,'now marked.')


if __name__=='__main__':
    check()
