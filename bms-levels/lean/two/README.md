# Exponentially long standard forms in two rows · [中文版](README.zh-CN.md)

Even with height fixed at two, adding six input columns can quadruple the output width plus one. For every natural number `k` and every general conversion method, [`exponential`](TowerVerified.lean) gives a valid input with `2 + 6(k+1)` columns and a standard form with exactly `3 × 4^(k+1) − 1` columns. Writing out every column takes exponential time. A compressed formula gives the width or a single column directly.

## A small example and two presets

In the [converter](../../index.html), select 原版数值 (ordinary levels) and enter

```text
(0,0)(1,0)(2,0)(3,0)(4,1)(4,0)
```

Normalize the matrix and display parent addresses. The result consists of four two-column blocks and one final column.

```text
(0,0)(1,1)(1,0)(3,3)(3,0)(5,5)(5,0)(7,7)(7,0)
```

| Base width b | Layers L | Omit two outer columns | Input width | Standard width |
| --- | --- | --- | ---: | ---: |
| 2 | 1 | Yes | 6 | 9 |
| 4 | 3 | Yes | 20 | 317 |
| 2 | 20 | No | 122 | 3,298,534,883,327 |

The last two rows correspond to the page’s two presets. In the last example, the final column has addresses `(2473901162496,0)` and levels `(6,0)`.

## Construction and proof

Use one-based parent addresses throughout. Write `G(D,P,a)` for the result of appending `P` to `D`, replacing the first column of `P` with `(a,0)` and adding the width of `D` to each positive address in its remaining columns. Let `E` be the single column `(0,0)` and let `H` be `(0,0)(1,1)`. The base consists of a root followed by `b−1` copies of `(1,1)`, where `b ≥ 2`.

1. To add a layer to the input, append a closing column to the inner block `P` to obtain `G(P,E,1)`. Then apply `X ↦ G(E,X,1)` three times. This adds four columns in total.
2. If the standard form of the inner block is `Q` of width `w`, start the output with `E` and apply `X ↦ G(Q,X,1)` four times. The result consists of four shifted copies of `Q` and a closing column, of total width `4w+1`.
3. A full layer applies `X ↦ G(H,X,2)` to both input and output, adding two more columns to each. Only the outermost layer may omit this step.

Set `e` to 1 for an omission and to 0 otherwise. After `L ≥ 1` layers the widths satisfy

$$
n=b+6L-2e,\qquad W=(b+1)4^L-1-2e.
$$

The key is to allow enclosing layers throughout the proof. The [copying lemma](TowerRank.lean) shows that if a tree `Q` is a proper prefix of a tree `R`, then `G(E,R,1)` and `G(Q,R,1)` have equal rank even with outer attachments and pending closing columns. [Induction on blocks](TowerBlocks.lean) applies the copying argument three times. [Standardness of the join](TowerCombine.lean) and the [base case](TowerStar.lean) prove the output is standard. Uniqueness in the general proof identifies it with the output of every general method.

## Lean interface and verification

- In [TowerPlan](TowerPlan.lean), `Plan` records `⟨b,L−1,omit⟩`. The [recognizer](TowerRead.lean) proves `recognize_iff` for the page’s base widths 2 and 4. The width modulo 6 selects a candidate, then the recognizer checks the entire input.
- In [TowerQuery](TowerQuery.lean), `Plan.column` descends into one block per layer. It returns both rows of addresses and levels. The valid positions run from 1 through `Plan.width`, inclusive.
- In [TowerVerified](TowerVerified.lean), `formula_correct` covers all `b ≥ 2`, including bases the page does not detect specially. The theorem `query_correct` relates recognized queries to the general algorithm using the ordinal rank of the expansion relation.

In the parent `lean` directory, run `python verify.py` first, then

```sh
python two/verify_two.py
```

The script rebuilds 21 modules in a temporary directory, runs 18 small cases and the 122-column example’s last-column check, and audits four axiom reports. With Node.js installed, you can also supply the local page.

```sh
python two/verify_two.py --page ../index.html
```

This executes the page’s algorithm, so use a trusted local copy. It compares both rows of parent addresses and levels with Lean at 7,724 positions across 28 inputs. The cases include both presets and addresses beyond JavaScript’s safe integer range. Lean verifies the mathematical algorithm. These examples test the page’s implementation.
