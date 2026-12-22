# BM4 normalization at arbitrary height · [中文版](README.zh-CN.md)

Given a valid finite BM4 level matrix, the converter finds the **unique standard matrix of the same height and rank**. Normalization can shorten a matrix or increase its width dramatically.

## Try a three-column example

Download [index.html](index.html) and open it in a browser with JavaScript and Web Worker support. Select 按列输入 (enter columns) and 原版数值 (ordinary levels). Paste the following input and click 标准化 (normalize).

```text
()(1,1)(2,2,1)
```

The output is `(0,0,0)(1,1,1)`. Expand 查看输入的数值深度与父地址 to inspect the input’s depths and parent addresses. Copy the addresses `(0,0,0)(1,1,0)(2,2,2)` back into the input box, select 原版父地址 (ordinary parent addresses), and normalize again. You should get the same result.

## Input formats

Each pair of parentheses gives one column of nonnegative integers, starting with row 1. Enter at least one column. The height is the length of the longest column, with a minimum of one. Short columns are padded with trailing zeros, so `()` denotes a zero column. To retain higher rows of zeros, write out the full height in at least one column.

- **Levels.** The first column is all zeros. In each column, positive entries must precede all zeros. In row 1, search left for the nearest strictly smaller entry. In row `r > 1`, start at this column’s parent in row `r−1` and follow that row’s parent chain. Choose the first column with a strictly smaller entry in row `r`. A cell without a parent must be zero. Otherwise its value must be exactly one greater than its parent’s value in the same row. For example, `()(1)(2,2)` is invalid because the last cell in row 2 has a parent of value 0, so the cell must contain 1.
- **Parent addresses.** Columns start at 1. Zero means no parent, and positive addresses must point left. Compute the length of each cell’s parent chain within its row. Applying the level rule to those depths must recover every original address. For example, `(0)(0)(1)` yields the same depths, but the search from the last column selects the nearer column 2. This converter therefore rejects the input. The [marked-parent converter](../bms-parents/README.md) accepts it.

## Standard matrices and normalization

In a [diagonal matrix](lean/BMTable.lean) of height `h`, every entry of column `i` is `i−1`. A [standard matrix](lean/BMOrder.lean) is reachable from some diagonal matrix of the same height by finitely many steps, possibly zero. Each step replaces a nonempty matrix `P` by a [fundamental-sequence expansion](lean/BMTurn.lean) `P.expand k` for any natural number `k`. The rank is the [well-founded rank](lean/BMAcc.lean) of this expansion relation.

1. Read the input as a parent matrix. Start comparing from the diagonal matrix of the same width. At the first mismatch, take the corresponding prefix, expand it, and truncate to the target width. This [test](lean/BMGreedy.lean) recognizes exactly the standard matrices. Those inputs remain unchanged.
2. Find the [first nonstandard prefix](lean/BMLocate.lean). Follow the descent at fixed width until one more step would give a standard matrix. The way that next matrix was generated identifies the copied block to edit.
3. Each [rewrite](lean/BMAdvance.lean) deletes a sibling block, raises the first entry of a block, or maps parent addresses back into the original block. It also updates references from later columns. Rank stays constant and lexicographic order strictly increases. Each loop has a width bound, so at fixed height only finitely many matrices can occur.

逐行分离 separates rows in advance. 稀疏分离 separates only where needed. 通用改写 tries fast rewrites first and restarts from the original input with sparse separation if the next step would exceed the width limit. 自动选择 also recognizes the two-row and rising-chain families below and can retrieve individual columns by formula.

## Exponential growth in two rows

In the [two-row family](lean/two/README.md), a full layer adds six input columns and changes the output width from `w` to `4w + 3`. The outermost layer can omit two columns on each side of this calculation. Select 两行指数 · 20 → 317 to see this example.

| Stage | Input width | Standard width |
| --- | ---: | ---: |
| Base | 4 | 4 |
| First full layer | 10 | 4 × 4 + 3 = 19 |
| Second full layer | 16 | 4 × 19 + 3 = 79 |
| Shortened outer layer | 20 | 4 × 79 + 1 = 317 |

Click 用通用改写复算 to check the 317 columns with the general algorithm. The example 试算两行 122 列 starts from two columns and adds 20 full layers. The formula gives `3 × 4²⁰ − 1 = 3,298,534,883,327` columns. Enter `3298534883327` as the column number to inspect the last column. Switching display modes gives levels `(6,0)` and parent addresses `(2473901162496,0)` without enumerating the preceding columns.

## What Lean proves

The [main results](lean/BMVerified.lean) cover all finite heights and widths. `normalize_correct` proves standardness, rank preservation, uniqueness at fixed height, and a width bound. `normalize_fixed` characterizes the fixed points. `methods_agree` proves agreement among the general Lean methods. `columns_iff` specifies the column interface. `convert_result` proves that a valid input gives a nonempty result that can be read back in either format.

For a valid input of height `h` and width `n`, the output width is at most

$$
2^{\min\left(\binom{n}{2},\,(n-1)\max(1,h-1)\right)}.
$$

Two additional proofs establish exact widths and agreement with the general algorithm on parent addresses and levels at every valid position.

- **[Two rows](lean/two/TowerVerified.lean).** For a base of width `b ≥ 2` and `L ≥ 1` full layers, the input has `b + 6L` columns and the output has `(b + 1) × 4^L − 1`. Shortening the outer layer subtracts two from both widths. Even the fixed base `b = 2` with full layers gives exponential growth. The [recognizer](lean/two/TowerRead.lean) covers the two bases used by the page, `b = 2` and `b = 4`.
- **[Rising chains](lean/extensions/README.md).** A chain with `f` splits has exactly `3 × 2^f` output columns. The [theorem](lean/extensions/RiseVerified.lean) gives, for every `n ≥ 4`, an input with `2n−5` rows and `n` columns whose standard form has `3 × 2^(n−3)` columns.

**Scope.** The page still displays an early notice that formal verification is incomplete. The [general proof guide](lean/README.md) calls this page `ordinary-bms.html`. In this repository it is `index.html`. Lean proves termination and correctness of the general algorithm and verifies the two formulas and column queries. Equivalence of the JavaScript and Lean implementations for every input, text parsing, and browser interactions remain outside the proofs. Large inputs can exhaust time or memory.

## Verification

Install Python 3.10 or later, Git, and Lean 4.33.1 with Lake. The page comparisons also require Node.js. From the repository root, run the following commands. The first setup downloads dependencies and the Mathlib cache.

```sh
cd bms-levels/lean
python verify.py --setup
python extensions/verify_extensions.py
python two/verify_two.py --page ../index.html
cd ..
python tests/compare.py
```

| Step | Checks |
| --- | --- |
| [General proof](lean/verify.py) | Rebuild 175 BM and 13 shared modules, run [13 examples](lean/BMExamples.lean), and audit [23 axiom reports](lean/BMAudit.lean). |
| [Rising chains](lean/extensions/verify_extensions.py) | Build 26 modules, run [32 small cases and a last-column query for a 100-column input](lean/extensions/RiseTests.lean), and audit four reports. |
| [Two rows](lean/two/verify_two.py) | Build 21 modules, run [18 small cases and a last-column query for a 122-column input](lean/two/TowerTests.lean), and audit four reports. With `--page`, compare addresses and levels in the page and Lean at [7,724 positions across 28 inputs](lean/two/CheckTwo.lean). |
| [Page comparisons](tests/README.md) | Run the page with Node.js and compare 139 outcomes with `BM.Table.columns`, including rejected inputs, full outputs, and small examples of both formulas. |

Omit `--setup` if the dependencies are available. Use `--jobs 1` with `verify.py` to reduce memory use. The last three checks reuse `lean/.build/lean` from the first. The proof scripts allow only `propext`, `Classical.choice`, and `Quot.sound`. Some shared modules may emit deprecation or style warnings. The page tests cover selected cases and execute the supplied HTML scripts. Use a trusted local copy.

[SHA256SUMS](lean/SHA256SUMS) covers the 197 files of the general proof bundle, including both versions of its guide. The page, extensions, and cross-checks are separate. Run `sha256sum -c SHA256SUMS` in `bms-levels/lean` if `sha256sum` is available.

The [third-party module in the shared proofs](lean/shared/OrdinalFormal/ReflectionTransport.lean) retains its provenance and modification notes. The included [Apache 2.0 license](lean/1Y-Apache-2.0.txt) applies to that code.
