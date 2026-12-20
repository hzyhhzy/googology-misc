"""Recompile the optional rising-chain proof after running ../verify.py."""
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
        if not name.startswith("Rise"):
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

    visit("RiseTests")
    missing = set(HERE.glob("Rise*.lean")) - set(files.values())
    if missing:
        raise ValueError(f"Unaudited Lean files: {missing}")
    return files


def audit(output):
    if "32 rising-chain tests passed" not in output or f"width={3 * 2**97}," not in output:
        raise ValueError("Missing small tests or n=100 test")
    for name in CHECKS:
        report = re.search(r"'(?:BM\.Table\.Rise\.)?" + name +
                           r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
        if not report:
            raise ValueError(f"No axiom report for {name}")
        if report[1] and (extra := set(re.split(r",\s*", report[1])) - core.ALLOW):
            raise ValueError(f"Unexpected axioms for {name}: {extra}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default=core.executable())
    cli.add_argument("--base", type=Path, default=HERE.parent/".build/lean",
                     help="output directory from ../verify.py")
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
    with TemporaryDirectory(prefix="bm4-rise-") as out:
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
            if name == "RiseTests":
                audit(run.stdout)
    print(f"OK. Checked {len(CHECKS)} axiom lists in {perf_counter()-start:.1f}s.")


if __name__ == "__main__":
    main()
