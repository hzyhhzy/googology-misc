"""Build the SCG/SSCG proofs from pinned sources and audit Lean's axiom reports."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
GM = "6b9cb9ddc400e857e358d92034f1211eb2ca7bee"
BM = "fd800eccc0d345f9d23dddbe86781d92c0de86b0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ENTRY = "SCGResults"
LIB = Path(".lake/build/lib/lean")
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) +)*import +(?:all +)?([\w'.]+)", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by)\b")
PRINT = re.compile(r"^#print axioms ([\w'.]+)$", re.M)
REPORT = re.compile(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_files():
    """Check the entire published source set, including the verification program."""
    files = {p.relative_to(HERE).as_posix() for folder in (HERE, HERE / "GM", HERE / "HardyGM")
             for p in folder.glob("*.lean")}
    files.update(("GM/LICENSE-GraphMinor", "lean-toolchain", "verify.py"))
    for line in (HERE / "SHA256SUMS").read_text("utf8").splitlines():
        digest, name = line.split("  ", 1)
        if name not in files:
            raise ValueError(f"Unexpected or duplicate file in SHA256SUMS: {name}")
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch: {name}")
        files.remove(name)
    if files:
        raise ValueError(f"Files missing from SHA256SUMS: {sorted(files)}")


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], encoding="utf8").strip()


def checkout(root, url, rev, setup):
    """Fetch only the pinned commit. Never switch an existing checkout."""
    if setup and (not root.exists() or not any(root.iterdir())):
        root.mkdir(parents=True, exist_ok=True)
        git(root, "init", "-q")
        git(root, "remote", "add", "origin", url)
    if not (root / ".git").exists():
        raise FileNotFoundError(f"Missing checkout at {root}. Use --setup.")
    if setup and subprocess.run(["git", "-C", root, "rev-parse", "--verify", "--quiet", "HEAD"],
                                stdout=subprocess.DEVNULL).returncode:
        print(f"Fetching {url} at {rev}", flush=True)
        git(root, "fetch", "-q", "--depth=1", url, rev)
        git(root, "checkout", "--detach", "-q", rev)
    pinned(root, rev)


def pinned(root, rev):
    if git(root, "rev-parse", "HEAD") != rev:
        raise ValueError(f"Expected {root} at {rev}")
    if subprocess.run(["git", "-C", root, "diff", "--quiet", "HEAD", "--"]).returncode:
        raise ValueError(f"Expected an unmodified checkout at {root}")


def sources(gm, bm):
    graph, roots, math = {}, {}, set()

    def visit(name):
        if name in graph:
            return
        if name.startswith("Mathlib."):
            math.add(name)
            return
        if name.startswith("GraphMinor."):
            root = gm
        elif name.startswith("Z2BM4.Source.Foundation."):
            root = bm
        elif name.startswith(("GM.", "Hardy", "SCG")):
            root = HERE
        else:
            raise ValueError("Unexpected import: " + name)
        src = (root / file(name, ".lean")).read_text("utf-8-sig")
        if root == HERE and (bad := FORBIDDEN.search(src)):
            raise ValueError(f"Forbidden token in {name}: {bad[0]}")
        roots[name] = root
        imports = set(IMPORT.findall(src))
        graph[name] = {x for x in imports if not x.startswith("Mathlib.")}
        for dep in sorted(imports):
            visit(dep)

    visit(ENTRY)
    local = {file(k, ".lean") for k, root in roots.items() if root == HERE}
    for folder in (HERE, HERE / "GM", HERE / "HardyGM"):
        for path in folder.glob("*.lean"):
            if path.relative_to(HERE) not in local:
                raise ValueError("Unreachable source: " + str(path))
    return graph, roots, sorted(math)


def file(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def library_paths(gm, math, setup):
    manifest = json.loads((gm / "lake-manifest.json").read_text("utf8"))
    packages = manifest["packages"]
    if {p["name"]: p["rev"] for p in packages}.get("mathlib") != MATHLIB:
        raise ValueError("Unexpected Mathlib revision")
    for p in packages:
        checkout(gm / ".lake/packages" / p["name"], p["url"], p["rev"], setup)
    if setup:
        subprocess.run(["lake", "exe", "cache", "get", *math], cwd=gm, check=True)
        pinned(gm, GM)
    libs = []
    for p in packages:
        package = gm / ".lake/packages" / p["name"]
        if setup:
            pinned(package, p["rev"])
        if (package / LIB).is_dir():
            libs.append(package / LIB)
    for mod in math:
        if not (gm / ".lake/packages/mathlib" / LIB / file(mod, ".olean")).is_file():
            raise FileNotFoundError(f"Missing {mod}. Run with --setup first.")
    return libs


def audit(name, text):
    found = set()
    for decl, items in REPORT.findall(text):
        bad = {x.strip() for x in items.split(",") if x.strip()} - ALLOWED
        if bad:
            raise ValueError(f"Unexpected axioms for {decl}: {bad}")
        found.add(decl)
    if name == ENTRY:
        expected = set(PRINT.findall((HERE / f"{ENTRY}.lean").read_text("utf8")))
        required = {"SCG.GMT.results", "SCG.GMT.answer", "SCG.GMT.maximal_answer",
                    "SCG.GMT.fgh_sqrt_bounds", "SCG.GMT.fgh_sandwich",
                    "SCG.Hardy.Native.endpoint_array", "SCG.Hardy.Native.step_array"}
        if not required <= expected or expected != found:
            raise ValueError(f"Missing or unexpected reports: {(expected | required) ^ found}")
    return len(found)


def build(args, graph, roots, libraries):
    out = args.output.resolve()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libraries])))
    opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true"]
    dest = {m: out / file(m, ".olean") for m in graph}
    start = time.monotonic()

    def compile_one(name):
        root = roots[name]
        target = dest[name]
        src = file(name, ".lean")
        if args.resume and name != ENTRY and target.is_file():
            stamp = target.stat().st_mtime_ns
            if (root / src).stat().st_mtime_ns <= stamp and all(
                    dest[d].stat().st_mtime_ns <= stamp for d in graph[name]):
                return None
        target.parent.mkdir(exist_ok=True, parents=True)
        flags = opts if name.startswith("GraphMinor.") else []
        run = subprocess.run([args.lean, "-j2", *flags, src, "-o", target], cwd=root, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8",
                             errors="replace")
        if run.returncode or "sorryAx" in run.stdout or "declaration uses `sorry`" in run.stdout:
            raise RuntimeError(f"Compilation failed for {name}\n{run.stdout}")
        count = audit(name, run.stdout)
        if name == ENTRY or args.verbose:
            print(run.stdout.rstrip(), flush=True)
        return count

    order = TopologicalSorter(graph)
    order.prepare()
    done = resumed = reports = 0
    ready, running = [], {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(running) < args.jobs:
                name = ready.pop()
                running[pool.submit(compile_one, name)] = name
            for future in wait(running, return_when=FIRST_COMPLETED)[0]:
                name = running.pop(future)
                count = future.result()
                resumed += count is None
                reports += count or 0
                done += 1
                if count is not None or done % 100 == 0:
                    print(f"[{done}/{len(graph)}] {name}", flush=True)
                order.done(name)
    print(f"OK. Rebuilt {done-resumed} modules, reused {resumed}, checked {reports} axiom "
          f"reports in {time.monotonic()-start:.1f}s.", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--setup", action="store_true", help="Fetch pinned dependencies and Mathlib cache")
    cli.add_argument("--check-files", action="store_true", help="Check SHA256SUMS only")
    cli.add_argument("--resume", action="store_true", help="Reuse up-to-date dependencies in --output")
    cli.add_argument("--verbose", action="store_true", help="Show all compiler output")
    cli.add_argument("--jobs", type=int, default=2, help="Number of concurrent Lean processes")
    cli.add_argument("--graph-minor", type=Path, default=HERE / ".deps/GraphMinor")
    cli.add_argument("--bm4", type=Path, default=HERE / ".deps/z2_eq_bm4")
    cli.add_argument("--output", type=Path, default=HERE / ".build/lean")
    cli.add_argument("--lean", default="lean", help="Executable for the pinned Lean toolchain")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("--jobs must be positive")
    check_files()
    print("SHA256SUMS OK", flush=True)
    if args.check_files:
        return
    if Path(args.lean).is_file():
        args.lean = str(Path(args.lean).resolve())
    toolchain = (HERE / "lean-toolchain").read_text("utf8").strip()
    version = toolchain.split(":v")[1]
    info = subprocess.check_output([args.lean, "--version"], cwd=HERE, encoding="utf8")
    if f"version {version}," not in info:
        raise ValueError(f"Expected {toolchain}, found {info.strip()}")
    print(info.strip(), flush=True)
    # Lean is run with three different working directories, one per source tree.
    os.environ["ELAN_TOOLCHAIN"] = toolchain
    gm, bm = args.graph_minor.resolve(), args.bm4.resolve()
    checkout(gm, "https://github.com/mahdi-jfri/GraphMinor.git", GM, args.setup)
    checkout(bm, "https://github.com/apgoucher/z2_eq_bm4.git", BM, args.setup)
    graph, roots, math = sources(gm, bm)
    print(f"{len(graph)} Lean modules, {len(math)} direct Mathlib imports", flush=True)
    libraries = library_paths(gm, math, args.setup)
    build(args, graph, roots, libraries)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8", errors="replace")
    main()
