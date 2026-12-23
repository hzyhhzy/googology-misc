# BMS normalization with unrestricted parents · [中文版](README.zh-CN.md)

[Download the three-mode converter](https://raw.githubusercontent.com/hzyhhzy/googology-misc/main/bms-free/index.html) · [Local HTML file](index.html) · [Research overview in Chinese](proofs/free-bms.zh-CN.md) · [Proof index](proofs/README.md)

Save `index.html` and open it in a browser with WebAssembly, Web Workers and DecompressionStream. The page contains the solver and runtime. It works offline without a server or a Python installation. On GitHub, use **Download raw file**.

## Using the converter

Choose how to interpret the input. The interface labels are in Chinese.

| Button | CLI mode | Interpretation |
| --- | --- | --- |
| 标记层级 | `levels` | Original BM4 levels. Recover the nearest eligible parent, then check that every number equals the length of its parent chain. |
| 标记父项 | `parents` | Explicit parent addresses. A positive parent in row $r>1$ must be a strict ancestor of the current column in row $r-1$. Nearer ancestors may be skipped. |
| 任意标记父项 | `free` | Each row independently specifies any earlier column or zero. A higher row may have a parent even if the row below it has none. |

Columns start at 1. Zero means no parent. Select **按列** to enter one column per pair of parentheses, starting at row 1. Missing trailing entries are zero, and `()` is an all-zero column. The shorthand `00 01 21` means `(0,0)(0,1)(2,1)`. Use parentheses and commas for multi-digit addresses. Select **按行** for one row per line, with row 1 at the top and spaces between entries.

Click **标准化** or press Ctrl + Enter. Switch between **父地址** (parent addresses) and **层级** (levels) for the same standard matrix. Click a cell to inspect its ancestor chain. **换算依据** lists the rules used. **复制结果** copies the full output, including columns outside the preview.

| Mode | Input | Parent addresses or status |
| --- | --- | --- |
| `levels` | `()(1,1)(2,2,1)` | `000 111` |
| `parents` | `()(1)(2)(3,1)` | `00 11` |
| `parents` | `00 01 21` | 输入有误 (invalid). Column 2 has no ancestor in row 1. |
| `free` | `00 01 21` | `00 10 20 10` |
| `free` | `00 10 11 20 10 52 40 70` | `00 11 20 30 40 50` |
| `free` | `000 111 021` | `000 111 110 333 300 300` |
| `free` | `000 111 022` | 尚未解决 (unresolved) |

## Coverage

A standard matrix is reachable by finitely many actual expansions from some diagonal matrix of the same height. Every finite backward parent matrix has a [unique standard representative](../bms-levels/lean/BMCover.lean) of the same height and [expansion rank](../bms-levels/lean/BMVerified.lean). Finding this representative in full generality remains open, even for two rows of arbitrary width.

The [BM4](../bms-levels/lean/README.md) and [marked-parent](../bms-parents/lean/README.md) algorithms cover all valid inputs in their respective domains and have Lean proofs. The [common entry point](engine/converter.py) also uses the marked-parent algorithm when an unrestricted input meets its hypotheses. Otherwise the [partial solver](engine/free_solver.py) uses proved formulas, rank-preserving rewrites and comparisons with matching bounds. These include results proved on paper. Only some rules have [Lean formalizations](engine/free-lean). The webpage runs the Python implementation.

**尚未解决** means the implemented rules and finite search did not complete a derivation. No candidate is returned. A one-sided bound or a finite sample of expansion terms cannot trigger success. A successful result is checked for standardness, height and faithful conversion back from levels. These checks alone do not establish equal rank. Editing the input, stopping a calculation or encountering an error clears the previous answer.

### Results beyond bounded widths

- At any height, [at most one positive entry per column](proofs/free-unary.zh-CN.md) suffices for an exact algorithm. The output uses just the first row and has rank below $\varepsilon_0$. General comparison tools include [marked bounds](proofs/free-envelope.zh-CN.md), [certified paths](proofs/free-network.zh-CN.md), [prefix dependencies](proofs/free-frontier.zh-CN.md) and [eventual behavior under copying](proofs/free-eventual.zh-CN.md).
- Two rows admit arbitrary lower parents if all upper parents lie in $\{0,1,b\}$ for any fixed $b$. More generally, [at most two columns targeted in both rows](proofs/free-low-layers.zh-CN.md) suffice. Further families allow [many successive blocks](proofs/free-band.zh-CN.md) and [ordered trees](proofs/free-projective.zh-CN.md) under additional conditions on cross references.
- For any two-row matrix one can [compare the rank with $\varepsilon_0$](proofs/free-decide.zh-CN.md) and [compute it exactly below $\zeta_\omega$](proofs/free-next-zeta.zh-CN.md). The latter bound is represented by `00 11 21 20`. Other rules apply above this threshold.
- Equal-rank prefixes can behave differently after appending the same column. Both `00 10` and `00 01` have rank $\omega$. Appending `21` yields standard forms `00 11` and `00 10 20 10` respectively. The way a copy reconnects to lower rows matters.

### Finite enumerations

Each cell of column $i$ independently takes one of $i$ values, hence $(n!)^h$ inputs for height $h$ and width $n$.

| Rows × columns | Solved / total | Unresolved | Distinct outputs |
| --- | ---: | ---: | ---: |
| 2 × 4 | 576 / 576 | 0 | 82 |
| 2 × 5 | 14,400 / 14,400 | 0 | 521 |
| 2 × 6 | 518,400 / 518,400 | 0 | 3,907 |
| 3 × 3 | 214 / 216 | 2 | 40 |
| 3 × 4 | 10,568 / 13,824 | 3,256 | 455 |

The [five-column index](engine/free-2x5.json) and [compressed six-column index](engine/free-2x6.tsv.gz) are for auditing. The webpage computes answers without these indexes. In a reproducible sample of 5,000 seven-column inputs, 4,997 were solved. One unresolved example is `00 11 22 10 02 44 20`.

The three-row counts include [Lean-checked comparisons](proofs/free-network.zh-CN.md) for 122 and 3,157 inputs respectively. Of the four-column results, [511 derivations](engine/free-3x4-paths.jsonl) use stored paths and search parameters. The solver reconstructs the steps and recomputes both endpoints. The two unresolved three-column matrices are [`000 011 222`](proofs/free-fork.zh-CN.md) and [`000 111 022`](proofs/free-jchain.zh-CN.md). Each has a lower bound. The latter's [expansion at index 1](proofs/free-jlayers.zh-CN.md) is solved.

## Running and checking the code

Run from `bms-free` with standard-library Python 3.12 or 3.13 and assertions enabled.

```sh
python -B engine/converter.py --mode levels "()(1,1)(2,2,1)"
python -B engine/converter.py --mode parents "()(1)(2)(3,1)"
python -B engine/converter.py --mode free 000 111 021 --trace
python -B engine/converter.py --mode free 000 111 022 --json
```

The default is `free`. Omit the input to read stdin, and use `--rows` for row layout. Exit codes 0, 2 and 3 correspond to JSON statuses `ok`, `unknown` and `invalid`. Only successful results include `parents`, `levels` and `rules`. Runtime failures are reported separately.

```sh
python -B tests/converter_test.py --full --jobs 4
python -B engine/check_free_census6.py
python -B engine/check_free_sample.py 7 --count 5000 --seed 7265143 --workers 2
python -B engine/check_free_solver.py 3 4 --budget 3 --deep 1
node tests/offline.mjs
```

The full converter test covers the four- and five-column two-row enumerations, [640 difficult six-column cases](engine/free-2x6-answers.tsv) and both three-row enumerations, including saved comparisons. The census checker verifies the six-column index. Add `--build --workers 4` to regenerate it. The offline test uses Node 24 built-ins to run the embedded worker, compare its output with native Python and test the interface logic with simulated controls.

For Lean, first follow the [marked-parent build instructions](../bms-parents/lean/README.md) using the default output paths. Then run

```sh
python -B engine/free-lean/build.py --jobs 2
python -B engine/check_free_network.py 3 3 --lean
python -B engine/check_free_network.py 3 4 --lean
```

To rebuild the offline page, use the pinned npm package. The [build script](web/build.py) verifies its SHA-512 digest. See [runtime notices](web/NOTICE.txt) for sources and licensing.

```sh
npm pack pyodide@0.27.7 --ignore-scripts
python -B web/build.py pyodide-0.27.7.tgz
node tests/offline.mjs
```
