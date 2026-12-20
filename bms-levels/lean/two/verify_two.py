"""Recompile the optional two-row proof after running ../verify.py."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify as core

CHECKS = ("recognize_iff", "formula_correct", "query_correct", "exponential")


def sources(base):
    files, visiting = {}, set()

    def visit(name):
        if name in files:
            return
        if name in visiting:
            raise ValueError(f"Cyclic imports at {name}")
        if not name.startswith("Tower"):
            if not (name in {"BMVerified", "BMConvert"} and (base / f"{name}.olean").is_file()):
                raise ValueError(f"Unexpected or missing dependency {name}")
            return
        visiting.add(name)
        src = HERE / f"{name}.lean"
        text = src.read_text(encoding="utf-8-sig")
        if hit := core.FORBIDDEN.search(text):
            raise ValueError(f"Forbidden token in {src.name}: {hit[0]}")
        for dep in core.IMPORT.findall(text):
            visit(dep)
        files[name] = src
        visiting.remove(name)

    visit("TowerTests")
    missing = set(HERE.glob("Tower*.lean")) - set(files.values())
    if missing:
        raise ValueError(f"Unaudited Lean files: {missing}")
    return files


def audit(output):
    stamp = f"n=122, width={3 * 4**20 - 1}, last-column first address=2473901162496"
    if "18 two-row tests passed" not in output or stamp not in output:
        raise ValueError("Missing small tests or n=122 test")
    for name in CHECKS:
        report = re.search(r"'(?:BM\.Table\.Tower\.)?" + name +
                           r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
        if not report:
            raise ValueError(f"No axiom report for {name}")
        if report[1] and (extra := set(re.split(r",\s*", report[1])) - core.ALLOW):
            raise ValueError(f"Unexpected axioms for {name}: {extra}")



NODE = r"""
const fs = require('node:fs'), vm = require('node:vm');
const code = fs.readFileSync(process.argv[1], 'utf8')
    .split('<script id="algorithm">')[1].split('</script>')[0];
vm.runInThisContext(code);
let result, plans = 0, samples = 0;
for (const row of fs.readFileSync(0, 'utf8').trim().split(/\r?\n/)) {
    if (row.startsWith("P ")) {
        const next = row.indexOf(" ", 2);
        const width = BigInt(row.slice(2, next));
        const input = JSON.parse(row.slice(next+1));
        const p = BMS.convert(BMS.parse(BMS.format(input)), "parents");
        result = BMS.run(p);
        if (result.method !== "two" || result.width !== width)
            throw new Error("Failed to recognize plan " + plans);
        if (((input.length === 20 && input[1][1] === 0) ||
             (input.length === 122 && input[1][1] === 1)) &&
            !BMS.identical(BMS.depths(input), BMS.twoExample(input.length === 122)))
            throw new Error("Button input differs from Lean");
        plans++;
    } else {
        const [i,...expected] = row.split(" ").map(BigInt);
        const actual = [true,false].flatMap(x => BMS.page(result,i,1,x)[0]);
        if (actual.length !== 4 || actual.some((x,j) => BigInt(x) !== expected[j]))
            throw new Error("Column differs in plan " + plans + " at " + i);
        samples++;
    }
}
if (plans !== 28 || samples !== 7724) throw new Error("Coverage: "+plans+", "+samples);
console.log("HTML matches Lean for", plans, "two-row inputs and", samples, "columns.");
"""


def compare(lean, env, page):
    run = subprocess.run([lean, "-j", "1", "-M", "2400", "-DwarningAsError=true",
                          "--run", "CheckTwo.lean"], cwd=HERE, env=env,
                         encoding="utf8", stdout=subprocess.PIPE)
    if run.returncode:
        print(run.stdout[-1200:])
        run.check_returncode()
    subprocess.run(["node", "-e", NODE, str(page.resolve())], input=run.stdout,
                   encoding="utf8", check=True)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default=core.executable())
    cli.add_argument("--base", type=Path, default=HERE.parent/".build/lean",
                     help="output directory from ../verify.py")
    cli.add_argument("--page", type=Path,
                     help="also compare a trusted local converter HTML with Lean using Node.js")
    args = cli.parse_args()
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    version = subprocess.check_output([lean, "--version"], cwd=HERE.parent, encoding="utf8")
    print(version.strip(), flush=True)
    if f"version {core.VERSION}," not in version:
        raise ValueError(f"Expected Lean {core.VERSION}")
    base = args.base.resolve()
    if not (base / "BMAudit.olean").is_file():
        raise SystemExit("Run python verify.py in the parent folder first.")
    files = sources(base)
    start = perf_counter()
    with TemporaryDirectory(prefix="bm4-tower-") as out:
        paths = [out, base, *[x for x in core.dependency_path() if x != HERE]]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")
        for i, (name, src) in enumerate(files.items(), 1):
            cmd = [lean, "-j", "1", "-M", "2400", "-DwarningAsError=true",
                   "-o", str(Path(out) / f"{name}.olean"), src.name]
            run = subprocess.run(cmd, cwd=HERE, env=env, encoding="utf8",
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(f"[{i}/{len(files)}] {name}", flush=True)
            if run.stdout.strip():
                print(run.stdout.rstrip(), flush=True)
            run.check_returncode()
            if name == "TowerTests":
                audit(run.stdout)
        if args.page:
            compare(lean, env, args.page)
    print(f"OK. Checked {len(CHECKS)} axiom lists in {perf_counter()-start:.1f}s.")


if __name__ == "__main__":
    main()
