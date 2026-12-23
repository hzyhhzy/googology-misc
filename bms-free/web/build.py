"""Rebuild the standalone page from reviewed Python sources and the pinned npm tarball."""

from pathlib import Path
import argparse
import base64
import gzip
import hashlib
import json
import tarfile

WEB = Path(__file__).resolve().parent
ROOT = WEB.parent
SHA512 = "RUSVJlhQdfWfgO9hVHCiXoG+nVZQRS5D9FzgpLJ/VcgGBLSAKoPL8kTiOikxbHQm1kRISeWUBdulEgO26qpSRA=="


def pack(data):
    b = bytearray(gzip.compress(data, compresslevel=9, mtime=0))
    b[9] = 255  # eliminate the platform byte in gzip headers
    return base64.b64encode(b).decode("ascii")


def sources():
    for directory in ("engine", "bms-one-row", "bms-two-row"):
        for path in sorted((ROOT / directory).glob("*.py")):
            if path.name != "check.py" and not path.name.startswith("check_"):
                yield path
    yield ROOT / "engine/free-3x4-paths.jsonl"


def build(tarball: Path):
    if hashlib.sha512(tarball.read_bytes()).digest() != base64.b64decode(SHA512):
        raise ValueError("Expected the original pyodide-0.27.7.tgz from npm")
    src = {p.relative_to(ROOT).as_posix(): p.read_text("utf8") for p in sources()}

    with tarfile.open(tarball) as tg:
        def read(name):
            return tg.extractfile("package/" + name).read()

        js = b"\n;\n".join([read("pyodide.asm.js"), read("pyodide.js"),
                            (WEB / "worker.js").read_text("utf8").encode()])
        parts = {
            "worker": pack(js),
            "wasm": pack(read("pyodide.asm.wasm")),
            "lock": pack(read("pyodide-lock.json")),
            "stdlib": pack(read("python_stdlib.zip")),
            "sources": pack(json.dumps(src, ensure_ascii=False, separators=(",", ":")).encode()),
        }
    template = (WEB / "template.html").read_text("utf8")
    notices = "\n\n".join(p.read_text("utf8") for p in
                         [WEB / "NOTICE.txt", *sorted(WEB.glob("*-license.txt"))])
    items = {
        "style": (WEB / "style.css").read_text("utf8"),
        "app": (WEB / "app.js").read_text("utf8"),
        "assets": json.dumps(parts, separators=(",", ":")),
        "notices": json.dumps(notices, ensure_ascii=False).replace("<", "\\u003c"),
    }
    for key, value in items.items():
        marker = "{{" + key + "}}"
        if template.count(marker) != 1 or "</script" in value.lower():
            raise ValueError(f"Bad template or nested end tag for {key}")
        template = template.replace(marker, value)
    out = ROOT / "index.html"
    out.write_text(template, encoding="utf8", newline="\n")
    print(f"Bundled {len(src)} files in {out.name}, {out.stat().st_size:,} bytes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tarball", type=Path)
    build(cli.parse_args().tarball)
