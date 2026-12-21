"""Check the offline HTML against BM.Table.Parents.convert and an independent input test."""
from __future__ import annotations

import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "lean"
sys.path.insert(0, str(CORE))
import verify

NODE = r"""
const fs = require("node:fs"), vm = require("node:vm");
const html = fs.readFileSync(process.argv[1], "utf8");
const engine = html.split('<script id="engine">')[1].split('</script>')[0];
const api = vm.runInNewContext(engine + "\nMarkedBMS;");
const encode = x => JSON.stringify(x);
// Parse the actual UI script and call its worker entry point on the four
// examples in the page. The numerical oracle for the corpus is Lean.
const ui = html.split("<script>")[1].split("</script>")[0];
new vm.Script(ui);
const worker = ui.slice(ui.indexOf("function compute()"),ui.indexOf("(()=>{"));
const examples = JSON.parse("[" + ui.split("examples=[")[1].split("];")[0] + "]");
if (examples.length !== 4) throw Error("missing examples");
for (const [i,s] of examples.entries()) {
  const p = api.validate(api.parse(s));
  const messages = [];
  const self = {postMessage: m => messages.push(m)};
  vm.runInNewContext(engine + "\n" + worker + "\ncompute();", {self, performance});
  self.onmessage({data:{p,full:false}});
  const result = messages.at(-1);
  if (result.type !== "done" || api.locate(result.r.answer) ||
      !api.ordinary(result.r.answer) || result.r.answer.length !== [3,7,5,5][i])
    throw Error("failed page example: " + s);
}
const expected = "(0,0)(1,1)(2,2)";
for (const [s, rows] of [["00 11 22",false],["（0，0）（1，1）（2，2）",false],
                         ["0 1 2\n0 1 2",true]]) {
  if (api.format(api.validate(api.parse(s,rows))) !== expected) throw Error("bad input format");
}
for (const s of ["(0)(-1)", "(0)(1.2)", "(0)(9007199254740993)"]) {
  let rejected = false;
  try { api.validate(api.parse(s)); } catch (_) { rejected = true; }
  if (!rejected) throw Error("invalid address accepted: " + s);
}
for (const raw of JSON.parse(fs.readFileSync(0,"utf8"))) {
  const s = raw.map(c => "(" + c.join(",") + ")").join("");
  let p;
  try { p = api.validate(api.parse(s)); }
  catch (_) { console.log("null"); continue; }
  const q = api.run(p).answer;
  if (p[0].length <= 2 && p.length <= 3) {
    const full = api.run(p,{quick:0}).answer;
    if (encode(q) !== encode(full)) throw Error("restart disagrees for " + s);
  }
  console.log(encode([q,api.depths(q)]));
}
"""


def marked(a):
    """Check rectangularization, strict leftwardness and row ancestry from scratch."""
    if not a:
        return False
    h = max(1, max(map(len, a)))
    grid = [col + [0] * (h - len(col)) for col in a]
    for i, col in enumerate(grid, 1):
        for r, target in enumerate(col):
            if not 0 <= target < i:
                return False
            if r == 0:
                continue
            j = grid[i-1][r-1]
            while j > target:
                j = grid[j-1][r-1]
            if j != target:
                return False
    return True


def fixtures(extended=False):
    # Every triangular address table of these dimensions, including invalid paths.
    for h, bound in enumerate([6, 5, 4, 3] if extended else [5, 4, 3, 3], 1):
        for n in range(1, bound+1):
            for cols in product(*(product(range(i), repeat=h) for i in range(1, n+1))):
                yield list(map(list, cols))
    yield from [
        [], [[]], [[1]], [[], [2]], [[], [0,1]], [[], [], [1,0,2]],
        [[], [1,1], [2,2,2]], [[], [1], [2], [3,1]],
        [[], [1], [2,2], [2,1], [2,2]],
        [[], [1,1], [2,2], [3,3,1], [4,3]],
        [[], [1,1,1], [2,2,2], [3,3,1], [4,3]],
        [[], [1,1], [2,1], [3,2]],
        [[], [1], [2,1], [3,1], [4,2]],
        [[], [1,1], [2,2], [3,1]],
        [[], [], [1,1], [2,2], [3,3]],
        [[], [1], [2,2,2], [3,1]],
    ]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default=verify.levels.executable())
    cli.add_argument("--page", type=Path, default=HERE.parent / "index.html")
    cli.add_argument("--base", type=Path, default=verify.OUTPUT)
    cli.add_argument("--levels", type=Path, default=verify.ORDINARY)
    cli.add_argument("--extended", action="store_true",
                     help="Add exhaustive 1x6, 2x5 and 3x4 tests")
    args = cli.parse_args()
    if not (args.base / "ParenVerified.olean").is_file():
        raise SystemExit("Run lean/verify.py first.")
    start = perf_counter()
    tables = list(fixtures(args.extended))
    browser = subprocess.run(["node", "-e", NODE, str(args.page.resolve())],
                             input=json.dumps(tables), stdout=subprocess.PIPE,
                             encoding="utf8", check=True).stdout.splitlines()
    if len(browser) != len(tables):
        raise ValueError("Incomplete HTML output.")
    print(f"Checked {len(browser)} HTML conversions. Comparing with Lean...", flush=True)
    cmd = [sys.executable, "-B", str(CORE / "run.py"), "--lean", args.lean,
           "--base", str(args.base), "--levels", str(args.levels)]
    payload = "".join(json.dumps(table) + "\n" for table in tables)
    result = subprocess.run(cmd, input=payload, encoding="utf8",
                            stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(result.stdout[-3000:])
    lean = result.stdout.splitlines()
    if len(lean) != len(tables):
        raise ValueError(f"Expected {len(tables)} results, got {len(lean)}.")
    accepted = 0
    for a, raw_js, raw_lean in zip(tables, browser, lean, strict=True):
        js, proof = json.loads(raw_js), json.loads(raw_lean)
        if js != proof or (proof is not None) != marked(a):
            raise ValueError(f"Mismatch on {a}: input check={marked(a)}, JS={js}, Lean={proof}")
        accepted += proof is not None
    print(f"OK. Parents and levels agree on {accepted} valid inputs. "
          f"Both rejected {len(tables)-accepted} inputs. Total: {perf_counter()-start:.1f}s.")


if __name__ == "__main__":
    main()
