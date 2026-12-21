"""Rebuild the marked BM4 converter and audit its kernel dependencies."""
from __future__ import annotations

import argparse
import importlib.util
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "bms-levels/lean"
# Keep the ordinary verifier's exact toolchain, Mathlib and shared-source setup.
spec = importlib.util.spec_from_file_location("levels_verify", BASE / "verify.py")
levels = importlib.util.module_from_spec(spec)
spec.loader.exec_module(levels)
AUDIT = "ParenAudit"
OUTPUT = HERE / ".build/lean"
ORDINARY = BASE / ".build/lean"


def sources():
    """Topological order of every parent module used by the audit and examples."""
    ordinary, _ = levels.sources()
    files = {}
    visiting = set()

    def visit(name):
        if name in files or name in ordinary:
            return
        if not name.startswith("Paren") or name in visiting:
            raise ValueError(f"Unexpected import or circular dependency: {name}")
        visiting.add(name)
        path = HERE / f"{name}.lean"
        text = path.read_text("utf-8-sig")
        if hit := levels.FORBIDDEN.search(text):
            raise ValueError(f"Forbidden token in {name}: {hit[0]}")
        for dep in levels.IMPORT.findall(text):
            visit(dep)
        visiting.remove(name)
        files[name] = path

    visit(AUDIT)
    return files


def audit(text):
    src = (HERE / f"{AUDIT}.lean").read_text("utf8")
    names = re.findall(r"^#print axioms ([\w.]+)", src, re.M)
    for required in ("BM.Table.Parents.normalize_correct", "BM.Table.Parents.columns_iff",
                     "BM.Table.InBounds.next", "BM.Table.markedLoop_correct"):
        if required not in names:
            raise ValueError("Missing end-to-end check: " + required)
    for name in names:
        match = re.search("'" + re.escape(name) +
                          r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
        if match is None:
            raise ValueError("Missing axiom report: " + name)
        if match[1] and (bad := set(re.split(r",\s*", match[1])) - levels.ALLOW):
            raise ValueError(f"Unexpected axioms for {name}: {bad}")
    return len(names)


def environment(output=OUTPUT, ordinary=ORDINARY):
    paths = [output.resolve(), ordinary.resolve(), *levels.dependency_path()]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")


def build(lean, output, ordinary):
    files = sources()
    version = subprocess.check_output([lean, "--version"], cwd=BASE, encoding="utf8")
    print(version.strip(), flush=True)
    if f"version {levels.VERSION}," not in version:
        raise ValueError(f"Expected Lean {levels.VERSION}")
    if not (ordinary / "BMAudit.olean").is_file():
        raise FileNotFoundError(f"Missing BMAudit.olean in {ordinary}. Run without --reuse-levels.")
    output.mkdir(exist_ok=True, parents=True)
    env = environment(output, ordinary)
    cmd = [lean, "-j", "1", "-M", "4200", "-DwarningAsError=true"]
    start = perf_counter()
    for i, (name, path) in enumerate(files.items(), 1):
        dest = output / f"{name}.olean"
        result = subprocess.run(cmd + ["-o", str(dest), path.name], cwd=HERE, env=env,
                                encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f"Failed to compile {name}:\n{result.stdout}")
        print(f"[{i}/{len(files)}] {name}", flush=True)
        if result.stdout.strip():
            print(result.stdout.rstrip(), flush=True)
        if name == AUDIT:
            reports = audit(result.stdout)
    print(f"OK. Rebuilt {len(files)} parent modules, checked {reports} axiom lists "
          f"in {perf_counter()-start:.1f}s.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default=levels.executable())
    cli.add_argument("--jobs", type=int, default=2, help="Parallel jobs for the ordinary dependencies")
    cli.add_argument("--setup", action="store_true", help="Fetch pinned Lake dependencies first")
    cli.add_argument("--reuse-levels", action="store_true", help="Use an already verified ordinary build")
    cli.add_argument("--levels", type=Path, default=ORDINARY, help="Ordinary build directory")
    cli.add_argument("--output", type=Path, default=OUTPUT, help="Parent build directory")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("--jobs must be positive")
    if args.setup:
        subprocess.run(["lake", "--keep-toolchain", "update"], cwd=BASE, check=True)
        subprocess.run(["lake", "exe", "cache", "get"], cwd=BASE, check=True)
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    if not args.reuse_levels:
        levels.build(lean, args.jobs, args.levels.resolve())
    build(lean, args.output.resolve(), args.levels.resolve())


if __name__ == "__main__":
    main()
