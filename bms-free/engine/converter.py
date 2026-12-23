"""The common offline and CLI entry point for the three BMS conventions."""

from __future__ import annotations

import json
import re
import sys

import parents
import free_bms
from parents import Row, depths, matrix_text, natural, standard

MODES = ("levels", "parents", "free")
LAYOUTS = ("columns", "rows")


class InputError(ValueError):
    """Malformed syntax or an invalid table in the selected convention."""


def _number(s: str) -> int:
    s = s.strip()
    if not re.fullmatch("[0-9]+", s):
        raise InputError("每格须填写一个非负整数，不能省略中间的格子。")
    try:
        return int(s)
    except ValueError as e:
        raise InputError("单格数字过长，请检查逗号和括号。") from e


def parse(text: str, layout: str = "columns") -> Row:
    """Keep (12) distinct from the compact two-row spelling 12."""
    if layout not in LAYOUTS:
        raise InputError("未知的输入排列方式。")
    text = text.translate(str.maketrans("（），", "(),")).strip()
    if not text:
        raise InputError("请至少输入一列。")
    if layout == "rows":
        rows = []
        for line in text.splitlines():
            if not line.strip():
                continue
            row = tuple(_number(s) for s in line.split())
            if rows and len(row) != len(rows[0]):
                raise InputError(f"第 {len(rows)+1} 行有 {len(row)} 格，需与首行的 {len(rows[0])} 格一致。")
            rows.append(row)
        return tuple(zip(*rows, strict=True))

    if "(" in text or ")" in text:
        columns = []
        pos = 0
        for m in re.finditer(r"\(([^()]*)\)", text):
            gap = text[pos:m.start()].strip()
            if gap and not (columns and gap == ","):
                raise InputError("请给每列加一对括号，列内用逗号分隔各行。")
            body = m[1].strip()
            columns.append(tuple(map(_number, body.split(","))) if body else (0,))
            pos = m.end()
        if not columns or text[pos:].strip():
            raise InputError("请检查括号是否成对，括号外不能混写其他数字。")
    else:
        columns = []
        for token in re.sub(r"\s*,\s*", ",", text).split():
            columns.append(tuple(map(_number, token.split(",") if "," in token else token)))
    height = max(map(len, columns))
    return tuple(c + (0,) * (height-len(c)) for c in columns)


def address_table(values: Row, mode: str) -> Row:
    if mode not in MODES:
        raise InputError("未知的换算模式。")
    if not values or not values[0]:
        raise InputError("请至少输入一行一列。")
    h = len(values[0])
    for i, c in enumerate(values, 1):
        if len(c) != h:
            raise InputError("各列高度不一致。")
        for r, x in enumerate(c, 1):
            if type(x) is not int or x < 0:
                raise InputError(f"第 {i} 列第 {r} 行须为非负整数。")
            if mode != "levels" and x >= i:
                raise InputError(f"第 {i} 列第 {r} 行的父地址为 {x}，只能填 0 到 {i-1}。")
            if mode == "parents" and r > 1 and x:
                path = parents.chain(values, i, r-2)
                if x not in path:
                    chain = " → ".join(map(str, parents.chain(values, i, r-2))) or "空"
                    raise InputError(
                        f"第 {i} 列第 {r} 行的父地址 {x} 不在第 {r-1} 行祖先链上。"
                        f"该链为 {chain}。如需独立指定地址，请选“任意标记父项”。"
                    )
    if mode == "levels":
        p = natural(values)
        for i, (got, expected) in enumerate(zip(values, depths(p), strict=True), 1):
            for r, (x, y) in enumerate(zip(got, expected, strict=True), 1):
                if x != y:
                    raise InputError(f"第 {i} 列第 {r} 行填了 {x}，按原版层级规则应为 {y}。")
        return p
    return values


def solve(p: Row, mode: str):
    """Only a completed derivation yields an answer. No rank sampling."""
    if mode == "levels":
        import ordinary_total

        return ordinary_total.normalize(p, sparse=True), ("ordinary",)
    if mode == "parents" or free_bms.marked(p):
        from marked_fast import solve as marked_solve

        return marked_solve(p).answer, ("marked",)
    import free_solver

    result = free_solver.normalize(p)
    if result is not None:
        return result
    return None


def convert_table(values: Row, mode: str) -> dict:
    if not __debug__:
        raise RuntimeError("请在启用断言的 Python 环境中运行。")
    p = address_table(values, mode)
    free_bms.validate(p)
    state = {"mode": mode, "input": p, "inputLevels": depths(p)}
    found = solve(p, mode)
    if found is None:
        return dict(state, status="unknown", message="尚未解决")
    answer, rules = found
    if not answer or not rules or parents.validate(answer) != len(p[0]) or not standard(answer):
        raise RuntimeError("输出未通过同高标准表检查。")
    levels = depths(answer)
    if natural(levels) != answer:
        raise RuntimeError("标准表层级回读失败。")
    if p != answer and free_bms.marked(p) and standard(p):
        raise RuntimeError("标准输入发生了变化。")
    return dict(state, status="ok", parents=answer, levels=levels, rules=rules)


def convert(text: str, mode: str = "free", layout: str = "columns") -> dict:
    try:
        return convert_table(parse(text, layout), mode)
    except InputError as error:
        return {"status": "invalid", "message": str(error)}


def run_json(raw: str) -> str:
    req = json.loads(raw)
    return json.dumps(convert(req["text"], req["mode"], req["layout"]), ensure_ascii=False)


def main():
    from argparse import ArgumentParser
    # Keep redirected JSON and diagnostics in UTF-8 on Windows as well.
    for stream in (sys.stdin, sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure") and not stream.isatty():
            stream.reconfigure(encoding="utf-8")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("matrix", nargs="*", help="matrix in column notation, or pipe via stdin")
    cli.add_argument("--mode", choices=MODES, default="free")
    cli.add_argument("--rows", action="store_true")
    cli.add_argument("--json", action="store_true")
    cli.add_argument("--trace", action="store_true")
    opts = cli.parse_args()
    text = " ".join(opts.matrix) if opts.matrix else sys.stdin.read()
    out = convert(text, opts.mode, "rows" if opts.rows else "columns")
    if opts.json:
        print(json.dumps(out, ensure_ascii=False))
    elif out["status"] == "ok":
        print("层级", matrix_text(out["levels"]))
        print("父地址", matrix_text(out["parents"]))
        if opts.trace:
            print(" → ".join(out["rules"]))
    else:
        print(out["message"], file=sys.stderr)
    return {"ok": 0, "unknown": 2, "invalid": 3}[out["status"]]


if __name__ == "__main__":
    sys.exit(main())
