"""Rebuild ordinary BM4, including the shared finite-demand sources."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import subprocess
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SHARED = HERE / "shared"
if not SHARED.is_dir():
    SHARED = ROOT / "ordinal-notations/lean/shared/src"
VERSION = "4.33.1"
MATHLIB = "eba3d887fc52c98627f4b81507c0efc3096e91b9"
DEPS = HERE / ".lake/packages"
# This checkout cache is optional and not needed for a fresh Lake setup.
TOOLS = ROOT / ".audit-1y-well-ordering/.tools"
WINDOWS_LEAN = TOOLS / f"lean-{VERSION}-windows/bin/lean.exe"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = "BMAudit"
IMPORT = re.compile(r"^import\s+([\w.]+)\s*$", re.MULTILINE)
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|skipKernelTC)\b")


def sources():
    """Follow the actual graph. Lean and Mathlib are provided separately."""
    files, edges = {}, {}
    def visit(name):
        if name in files:
            return
        local = name.startswith("BM")
        src = (HERE if local else SHARED).joinpath(*name.split(".")).with_suffix(".lean")
        if not src.is_file():
            raise FileNotFoundError(f"Missing Lean source for {name}: {src}")
        text = src.read_text("utf-8-sig")
        if local and (hit := FORBIDDEN.search(text)):
            raise ValueError(f"Forbidden token in {name}: {hit[0]}")
        deps = [mod for mod in IMPORT.findall(text)
                if mod not in {"Init", "Std"} and not mod.startswith("Mathlib.")]
        for dep in deps:
            visit(dep)
        files[name] = src
        edges[name] = deps
    visit(AUDIT)
    missing = set(HERE.glob("BM*.lean")) - set(files.values())
    if missing:
        raise ValueError(f"Unaudited local files: {missing}")
    return files, edges


def executable():
    if os.environ.get("LEAN"):
        return os.environ["LEAN"]
    return shutil.which("lean") or (str(WINDOWS_LEAN) if WINDOWS_LEAN.is_file() else "lean")


def cache_dirs(directory):
    return sorted(p.resolve() for p in directory.glob("*/.lake/build/lib/lean") if p.is_dir())


def dependency_path():
    marker = "Mathlib/SetTheory/Ordinal/Rank.olean"
    if os.environ.get("LEAN_PATH"):
        paths = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
        paths = [x for x in paths if not (x / "BMTable.olean").exists()
                 and not (x / "FiniteDemandCore.olean").exists()]
        if any((x / marker).exists() for x in paths):
            return paths
    if (DEPS / "mathlib/.lake/build/lib/lean" / marker).is_file():
        return cache_dirs(DEPS)
    cached = TOOLS / f"mathlib4-{MATHLIB}/.lake/build/lib/lean"
    if (cached / marker).is_file():
        return [cached, *cache_dirs(TOOLS.parent / "formalization/Concrete/.lake/packages")]
    raise SystemExit("Missing Mathlib oleans. Run python verify.py --setup to fetch the pinned packages.")


def audit(text):
    names = re.findall(r"^#print axioms ([\w.]+)", (HERE / f"{AUDIT}.lean").read_text("utf8"), re.M)
    if "BM.Table.normalize_correct" not in names or "BM.Table.columns_iff" not in names:
        raise ValueError("The end-to-end checks are missing.")
    for name in names:
        report = re.search("'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
        if report is None:
            raise ValueError("Missing axiom report: " + name)
        if report[1] and (bad := set(re.split(r",\s*", report[1])) - ALLOW):
            raise ValueError(f"Unexpected axioms for {name}: {bad}")
    return len(names)


def build(lean, jobs, output):
    files, edges = sources()
    version = subprocess.check_output([lean, "--version"], cwd=HERE, encoding="utf8")
    print(version.strip(), flush=True)
    if f"version {VERSION}," not in version:
        raise ValueError(f"Expected Lean {VERSION}")
    output.mkdir(exist_ok=True, parents=True)
    paths = [output, *dependency_path()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")
    cmd = [lean, "-j", "1", "-M", "2400"]
    def compile_one(name):
        dest = output.joinpath(*name.split(".")).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        wd = HERE if name.startswith("BM") else SHARED
        # Third-party sources retain their original deprecation warnings.
        strict = ["-DwarningAsError=true"] if name.startswith("BM") else []
        result = subprocess.run(cmd + strict + ["-o", str(dest), str(files[name].relative_to(wd))],
                                cwd=wd, env=env, encoding="utf8",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f"Failed to compile {name}:\n{result.stdout}")
        return result.stdout

    start = perf_counter()
    pending = list(files)
    done, running = set(), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for name in pending.copy():
                if len(running) >= jobs:
                    break
                if done.issuperset(edges[name]):
                    running[pool.submit(compile_one, name)] = name
                    pending.remove(name)
            if not running:
                raise ValueError("Unresolved dependencies")
            ready, _ = wait(running, return_when=FIRST_COMPLETED)
            for fut in ready:
                name = running.pop(fut)
                text = fut.result()
                done.add(name)
                print(f"[{len(done)}/{len(files)}] {name}", flush=True)
                if text.strip():
                    print(text.rstrip(), flush=True)
                if name == AUDIT:
                    reports = audit(text)
    shared = sum(not k.startswith("BM") for k in files)
    print(f"OK. Rebuilt {len(done)-shared} BM modules and {shared} shared modules, "
          f"checked {reports} axiom lists in {perf_counter()-start:.1f}s.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default=executable())
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--setup", action="store_true", help="Fetch the pinned Lake dependencies and Mathlib cache first")
    ap.add_argument("--output", type=Path, default=HERE/".build/lean")
    args = ap.parse_args()
    if args.setup:
        subprocess.run(["lake", "--keep-toolchain", "update"], cwd=HERE, check=True)
        subprocess.run(["lake", "exe", "cache", "get"], cwd=HERE, check=True)
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    build(lean, args.jobs, args.output.resolve())


if __name__ == "__main__":
    main()
