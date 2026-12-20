"""Compare the converter embedded in the distributable HTML with BM.Table.columns.

After running lean/verify.py use python tests/compare.py. Requires Node.js.
These sample checks do not add any premises to the Lean theorems.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import subprocess
from time import perf_counter

import sys
import os

HERE=Path(__file__).resolve().parent
CORE=HERE.parent/'lean'
sys.path.insert(0,str(CORE))
import verify

NODE=r"""
const fs=require('node:fs'),vm=require('node:vm');
const html=fs.readFileSync(process.argv[1],'utf8');
const code=html.split('<script id="algorithm">')[1].split('</script>')[0];
vm.runInThisContext(code);
const rows=JSON.parse(fs.readFileSync(0,'utf8'));
for(const [method,input,out,raw] of rows){
  let p;
  const text=raw.map(c=>'('+c.join(',')+')').join('');
  try {p=BMS.convert(BMS.parse(text),input)}
  catch(e){console.log('[null,"reject"]'); continue}
  const res=BMS.run(p,method==='restart'?'sparse':method);
  if(res.width>10000n) throw new Error("unexpectedly large test output");
  const list=BMS.page(res,1n,Number(res.width),out==='parents');
  console.log(JSON.stringify([list,res.method],(_,x)=>typeof x==='bigint'?Number(x):x));
}
"""


def fixtures():
    modes=('auto','general','sparse','reference','restart')
    formats=('numeric','parents')
    for a in ([],[[]],[[],[]],[[1]],[[],[1],[2,2]],[[],[0,1]],[[],[1,1],[2,2,1]],
              [[],[],[1,1]],[[],[1],[2,1]],[[],[1,1],[2,2],[3,3,1],[4,3]],
              [[],[1],[2,2],[2,1],[2,2]],[[],[1],[3,1]],[[],[1,1,0],[2,1,1]]):
        for m,f in product(modes,formats):
            yield m,f,formats[(modes.index(m)+formats.index(f))%2],a
    for s in ('000 110 221','000 100 210 321','000 110 220 331 430',
              '0000 1100 2200 3311','00 00 11 22 33 44'):
        yield 'auto','numeric','numeric',[list(map(int,c)) for c in s.split()]
    # Include both formula families where the general algorithm is affordable.
    for p in [[[0,0,0],[1,1,0],[2,2,2],[3,2,0]],
              [[0,0],[1,0],[2,0],[3,0],[4,4],[4,0]]]:
        for out in formats:
            yield 'auto','parents',out,p


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean',default=verify.executable())
    cli.add_argument('--page',type=Path,default=HERE.parent/'index.html')
    cli.add_argument('--base',type=Path,default=CORE/'.build/lean')
    args=cli.parse_args()
    base=args.base.resolve()
    if not (base/'BMAudit.olean').is_file():
        raise SystemExit("Run python verify.py in the lean directory first.")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[base,*verify.dependency_path()])))
    lean=str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    rows=list(fixtures())
    start=perf_counter()
    js=subprocess.run(['node','-e',NODE,str(args.page.resolve())],
                      text=True,encoding='utf-8',input=json.dumps(rows),
                      check=True,stdout=subprocess.PIPE)
    answers=[json.loads(s) for s in js.stdout.splitlines()]
    if len(answers)!=len(rows):
        raise AssertionError((len(answers),len(rows)))
    inputs=''.join(f'{m},{f},{o}:'+json.dumps(a)+'\n' for m,f,o,a in rows)
    res=subprocess.run([lean,'-j','1','-M','2400','--run',str(HERE/'CheckOrdinaryHtml.lean')],
                       text=True,cwd=CORE,env=env,encoding='utf-8',input=inputs,stdout=subprocess.PIPE)
    if res.returncode:
        print(res.stdout[-1500:])
        res.check_returncode()
    actual=res.stdout.splitlines()
    if len(actual)!=len(rows):
        raise AssertionError((len(actual),len(rows),actual[:5]))
    for i,(line,(expected,_)) in enumerate(zip(actual,answers)):
        got=json.loads(line)
        if expected!=got:
            raise AssertionError((i,rows[i],expected,got))
    if len(rows)!=139 or not {'reject','chain','two'}.issubset(v for _,v in answers):
        raise AssertionError('Missing coverage')
    print('matched',len(rows),'modes',dict(Counter(m for m,_,_,_ in rows)),
          'HTML branches',dict(Counter(v for _,v in answers)),
          round(perf_counter()-start,2),'s')


if __name__=='__main__':main()
