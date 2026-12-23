"""Build the unrestricted comparison lemmas against the two verified targets."""
from __future__ import annotations

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import argparse
import os
import re
import sys
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PARENTS = ROOT / "bms-parents/lean"
sys.path.insert(0, str(PARENTS))
import verify

OUT = HERE / ".build"
OUT.mkdir(exist_ok=True)
env = verify.environment()
env["LEAN_PATH"] = str(OUT) + os.pathsep + env["LEAN_PATH"]
cmd = [str(verify.levels.executable()), "-j", "1", "-M", "4200", "-DwarningAsError=true"]


def run(name, payload):
    p = subprocess.run(cmd + ["--run", "Free" + name + ".lean"], input=payload,
                       capture_output=True, encoding="utf8", cwd=HERE, env=env)
    if p.returncode:
        raise RuntimeError(p.stdout[-2000:] + p.stderr[-2000:])
    return p.stdout.splitlines()


def build(name):
    text = (HERE / (name + ".lean")).read_text("utf8")
    if match := verify.levels.FORBIDDEN.search(text):
        raise RuntimeError(f"{name} contains {match[0]}")
    proc = subprocess.run(cmd + ["-o", str(OUT / (name + ".olean")), name + ".lean"],
                          cwd=HERE, env=env, capture_output=True, encoding="utf8")
    report = proc.stdout + proc.stderr
    if proc.returncode:
        raise RuntimeError(f"{name} failed\n{report}")
    for ax in re.findall(r"depends on axioms:\s*\[([^\]]+)\]", report):
        if set(re.split(r",\s*", ax)) - verify.levels.ALLOW:
            raise RuntimeError(f"Unexpected kernel dependency in {name}: {ax}")
    if report.strip():
        print(report.strip(), flush=True)
    return report.count("depends on axioms:") + report.count("does not depend on any axioms")


def check_all(jobs):
    graph = {
        p.stem: {x for x in verify.levels.IMPORT.findall(p.read_text("utf8")) if x.startswith("Free")}
        for p in HERE.glob("Free*.lean")
    }
    count, done, running = 0, set(), {}
    with ThreadPoolExecutor(jobs) as pool:
        while graph or running:
            for name in sorted(graph):
                if len(running) == jobs:
                    break
                if graph[name] <= done:
                    running[pool.submit(build, name)] = name
                    del graph[name]
            if not running:
                raise ValueError(f"Missing or circular imports: {graph}")
            for f in wait(running, return_when=FIRST_COMPLETED)[0]:
                count += f.result()
                done.add(running.pop(f))
            print(f"{len(done)} modules complete", flush=True)
    print(f"OK {len(done)} modules, {count} #print axioms reports")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("names", nargs="*", help="module suffixes in dependency order")
    cli.add_argument("--jobs", type=int, default=2)
    args = cli.parse_args()
    if args.names:
        for name in args.names:
            if not re.fullmatch("[A-Za-z0-9]+", name):
                cli.error("invalid module name")
            build("Free" + name)
    else:
        check_all(args.jobs)
