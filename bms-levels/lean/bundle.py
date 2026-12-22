"""Generate the Lake configuration and a portable, source-only ZIP."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
from verify import HERE, MATHLIB, ROOT, SHARED, sources

NAME = "bm4_levels"
ORIG = ROOT / "ordinal-notations/lean"
OUT = HERE / ".build" / "bm4-levels-lean.zip"
LICENSE = "1Y-Apache-2.0.txt"


def configuration(files, shared):
    def globs(names):
        return "[\n" + "".join(f'  "{x}",\n' for x in sorted(names)) + "]"
    return f'''name = "{NAME}"
defaultTargets = ["BM4Levels"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "{MATHLIB}"

[[lean_lib]]
name = "BM4Shared"
srcDir = "{shared}"
roots = []
globs = {globs(x for x in files if not x.startswith("BM"))}
moreLeanArgs = ["-M", "2400", "-j", "1"]

[[lean_lib]]
name = "BM4Levels"
roots = []
globs = {globs(x for x in files if x.startswith("BM"))}
moreLeanArgs = ["-M", "2400", "-j", "1"]
'''


def manifest():
    local = HERE / "lake-manifest.json"
    source = ORIG / "shared/lake-manifest.json"
    data = json.loads((source if source.is_file() else local).read_text("utf8"))
    if next(x for x in data["packages"] if x["name"] == "mathlib")["rev"] != MATHLIB:
        raise ValueError("Unexpected Mathlib revision")
    data["name"] = NAME
    return json.dumps(data, ensure_ascii=False, indent=2) + "\n"


def write_package(target, files):
    standalone = SHARED == HERE / "shared"
    contents = {
        "lakefile.toml": configuration(files, "shared").encode("utf8"),
        "lake-manifest.json": manifest().encode("utf8"),
        LICENSE: ((HERE if standalone else ORIG / "licenses") / LICENSE).read_bytes(),
    }
    for name in ("verify.py", "bundle.py", "lean-toolchain", "README.md", "README.zh-CN.md", ".gitignore"):
        contents[name] = (HERE / name).read_bytes()
    for mod, f in files.items():
        path = f.name if mod.startswith("BM") else "shared/" + f.relative_to(SHARED).as_posix()
        contents[path] = f.read_bytes()
    manifest_text = "".join(hashlib.sha256(data).hexdigest() + "  " + path + "\n"
                            for path, data in sorted(contents.items()))
    contents["SHA256SUMS"] = manifest_text.encode("utf8")
    target.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(target, "w") as z:
        for name, data in sorted(contents.items()):
            z.writestr(ZipInfo("bm4-levels/" + name), data, compress_type=ZIP_DEFLATED)
    print(hashlib.sha256(target.read_bytes()).hexdigest(), target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", action="store_true", help="Only regenerate local Lake metadata")
    parser.add_argument("--out", type=Path, default=OUT)
    args = parser.parse_args()
    files, _ = sources()
    if args.config:
        root = "shared" if SHARED == HERE / "shared" else "../../ordinal-notations/lean/shared/src"
        (HERE / "lakefile.toml").write_text(configuration(files, root), encoding="utf8")
        (HERE / "lake-manifest.json").write_text(manifest(), encoding="utf8")
    else:
        write_package(args.out, files)
