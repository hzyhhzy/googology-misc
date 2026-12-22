# BMS normalization with marked parents at arbitrary height · [中文版](README.zh-CN.md)

Specify parents by absolute column number to find the **unique standard matrix of the same height and rank**. You may skip nearer parents. Each positive address above the first row must lie on the strict ancestor chain of the same column in the preceding row.

[Offline converter](index.html) · [Lean 4 proof and verification](lean/README.md) · [Page comparisons](tests/README.md)

## Try an example

Download `index.html`, open it in a browser supporting JavaScript and Web Workers, and enter these columns.

```text
(0,0)(1,0)(2,0)(3,1)
```

The first-row ancestor chain of column 4 is `3 → 2 → 1 → 0`, so row 2 may point directly to 1. Click 标准化 (normalize) to obtain **`(0,0)(1,1)`**. Choosing column 3 as the second-row parent would define a different input. Click a cell to inspect its address and ancestor chain.

## Input rules

- Each pair of parentheses denotes one column. Columns start at 1, and 0 means no parent. List entries from row 1 upward. Trailing entries default to zero, and `()` is a zero column. Supply at least one column. The height is the longest column length, with a minimum of one.
- Each address in column `i` must be less than `i`. The first row can point to any earlier column. For row `r+1`, start at the same column’s parent in row `r` and repeatedly follow parents in row `r`. Any positive address you reach is eligible. After a zero, all higher entries in that column must be zero.
- In row mode, put each row on a separate line with spaces between entries. In column mode, delimit multi-digit addresses with parentheses and commas, as in `(12,3,0)`.
- Switch the output between 父地址 (parent addresses) and 层级 (levels). A level counts the steps along the current row’s parent chain to a column with no parent. This page always reads absolute addresses. For level inputs use the [ordinary BM4 converter](../bms-levels/README.md).

| Input | Interpretation |
| --- | --- |
| `(0)(0)(1)` | Valid. Column 3 skips column 2. The standard form is `(0)(1)`. |
| `(0,0)(1,0)(2,2)(2,1)(2,2)` | Valid. The standard form is `(0,0)(1,1)(2,2)`. |
| `(0,0)(0,0)(2,0)(3,1)` | Invalid. The first-row chain of column 4 reaches only 3 and 2, so row 2 cannot point to 1. |
| `(0)(2)` | Invalid. Column 2 points to itself. |

[Ordinary parent matrices](../bms-levels/README.md) additionally require the nearest-smaller rule applied to the levels to recover every parent. On this domain, [`normalize_ordinary`](lean/ParenNormalize.lean) proves that the two converters agree.

## What normalization means

In a diagonal matrix of height `h`, every entry of column `i` equals `i−1`. A matrix is standard if it can be reached from a diagonal matrix of the same height by finitely many [BMS fundamental-sequence expansions](../bms-levels/lean/BMTurn.lean), including zero steps. Rank refers to the [well-founded rank](../bms-levels/lean/BMAcc.lean) of that relation. Normalization preserves rank and can increase or decrease the number of columns.

The [Lean program](lean/ParenVerified.lean) reads addresses, checks validity, and returns the standard form of each valid input. Its total correctness proof covers arbitrary finite sizes. The fast method checks local conditions at each step and can invoke the ordinary converter when its input requirements hold. If the attempt fails, the reference method restarts from the original input. The theorem [`withLimit_eq`](lean/ParenNormalize.lean) proves that the attempt limit never changes the result.

The offline page has a separate JavaScript implementation with batch projection and progress reporting. The repository includes comparison tests. The Lean theorems apply directly to the Lean implementation. Selecting 只用参考算法 (reference algorithm only) may slow the run considerably. If reference preprocessing produces `N` columns, later working matrices have width at most `2^(N−1)`, with `N ≤ n+(n−1)(h−1)`. The bound concerns width. Runs can still take a long time. Stopping a run discards intermediate matrices.

## Dropping the ancestor requirement

For matrices whose only restriction is that all addresses point left, [ParenRank.lean](lean/ParenRank.lean) proves well-foundedness and existence and uniqueness of a same-height standard representative of equal rank. [ParenLoose.lean](lean/ParenLoose.lean) verifies a specific example that violates the ancestor requirement. The general executable converter on this page accepts only inputs satisfying that requirement.
