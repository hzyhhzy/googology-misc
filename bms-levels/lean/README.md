# Lean 4 proof of normalization for ordinary BM4 levels · [中文版](README.zh-CN.md)

This directory contains an executable converter and its correctness proof for arbitrary finite height and width. The external interface requires at least one row and one column. Internal matrices can have zero columns. In level mode, a higher row searches the previous row’s parent chain for the first strictly smaller value in the current row. A positive value must exceed its parent by exactly one. In address mode, the level rule must recover every supplied parent.

The main theorems are **`BM.Table.normalize_correct` and `BM.Table.columns_iff` in [BMVerified.lean](BMVerified.lean)**. A standard matrix can be reached from a diagonal matrix of the same height by actual expansions. Rank means the well-founded rank of the fundamental-sequence expansion relation. The proof assumes neither a conjectured strength for the notation system nor a normalization theorem for arbitrary parent choices. It proves the algorithm’s correctness from its definitions.

## Verification

The project pins Lean `v4.33.1` and Mathlib revision `eba3d887fc52c98627f4b81507c0efc3096e91b9`. Install Python 3.10 or later, Git, and Lean with Lake. From this directory run

```sh
python verify.py --setup
```

Lake fetches dependencies and the Mathlib cache. The script rebuilds 175 BM modules and 13 shared modules from source, runs 13 conversion examples, and checks the 23 `#print axioms` reports in [BMAudit.lean](BMAudit.lean). The allowed set is `propext`, `Classical.choice`, and `Quot.sound`. BM modules treat warnings as errors. The shared package keeps its original settings and may emit deprecation warnings, for example about the old name `Transitive` in `FiniteDemandReflection.lean`.

With dependencies in place, run `python verify.py`. The script checks `LEAN_PATH` first and can also locate the project’s Lake cache and the pinned tools from the original workspace. Use `--lean` to select the compiler or `--jobs 1` to reduce memory use. Each run rebuilds the checked modules in import order, writing to `.build/lean` by default. Compiled artifacts are excluded from the bundle.

To run the checks directly with Lake, use

```sh
lake --keep-toolchain update
lake exe cache get
lake build
lake env lean BMAudit.lean
```

The original development workspace uses `../../ordinal-notations/lean/shared/src`. This repository and the standalone ZIP include the same 13 sources under `shared/` along with Lake metadata and SHA-256 checksums. Run `python bundle.py` to recreate `.build/bm4-levels-lean.zip`. The archive excludes Lean binaries, Mathlib caches, and machine-specific absolute paths.

## Examples

Save the following code as a Lean file and run it with `lake env lean Example.lean` after a Lake build. Inputs and outputs are lists of columns. The height is the length of the longest column, with a minimum of one. Short columns are padded with zeros.

```lean
import BMVerified
open BM.Table

#eval columns [[], [1,1], [2,2,1]]
-- some [[0,0,0], [1,1,1]]

#eval columns [[], [1], [2,2]]
-- none

#eval columns [[], [1,1], [2,2,2]] .sparse .parents .numbers
-- some [[0,0,0], [1,1,1]]

#eval columns [[], [1,1], [2,2], [3,3,1], [4,3]]
-- some [[0,0,0],[1,1,1],[2,1,0],[1,1,0],[2,2,1],[3,2,0],[2,2,0],[3,3,1],[4,3,0]]
```

`columns A method fmt out` defaults to `.auto .numbers .numbers`. Both formats can be `.numbers` or `.parents`. The `.reference` method separates row by row, `.sparse` separates only when necessary, and `.auto` tries fast rewrites first. Use `.fast W` to set a width limit for that phase. A limit of zero tests the restart. An invalid input returns `none`.

## The main theorem

Fix a height `h`, a parent matrix `P : BM.Table h`, and a proof `o` that `P` is `Ordinary`. For any `method : Method`, put `Q := P.normalize o method`. Then `normalize_correct` proves

```lean
Q.Standard ∧ rho Q = rho P ∧ Q.Ordinary ∧
Q.n ≤ (P.prepare true).widthBound ∧ Q.n ≤ 2^(exponent h P.n) ∧
(∀ S : Table h, S.Standard → rho S = rho P → S = Q)
```

`normalize_fixed` states that the output equals the input exactly when the input is standard. `methods_agree` proves that all general methods give the same output. `convert_iff` and `columns_iff` connect these results to the finite input and output interfaces.

In particular, `columns A method fmt out = some B` holds exactly when there are same-height matrices `P,Q` such that `A` decodes to a valid `P`, `Q.Standard`, `rho Q = rho P`, and `B = Q.display out`. The predicate recognized by `numeric_accept` is exactly `ValidNumbers`. The theorem `convert_result` proves that every valid input gives a nonempty output and that reading either representation recovers the same matrix.

## Proof outline

1. [BMTable](BMTable.lean), [BMTurn](BMTurn.lean), and [BMOrder](BMOrder.lean) define addresses, joins, copying, and descent. Rows and columns start at 1, and address 0 means no parent. `Step A B` requires a nonempty `B` and `A = B.expand k` for some natural number `k`. The predicate `Standard P` means `Desc (diag h m) P` for some `m`, allowing any finite number of such steps, including zero.
2. In [BMAcc](BMAcc.lean), `step_wf` proves well-foundedness for all finite triangular parent matrices using `FiniteDemand.initial_representation` and `FiniteDemand.HostAmbient.actual`. The definition of `rho` is `IsWellFounded.rank Step`. The equation `rho_eq` makes it the supremum of the successors of the immediate descendants’ ranks. The combinatorial proofs use the `Rank` interface in [BMOrder](BMOrder.lean). [BMVerified](BMVerified.lean) discharges this interface using `ordinalRank` and `equal_iff_rho`, leaving no `[Rank h]` parameter. Lean and Mathlib carry out the finite reflection argument. The proof makes no claim to formalize that argument inside a weaker subtheory.
3. [BMLevels](BMLevels.lean), [BMNumeric](BMNumeric.lean), and [BMShift](BMShift.lean) prove the nearest-smaller lookup rule, the unit increments, the round trip between levels and parents, and the formula for depth shifts under expansion. The theorem `expansion_values` identifies parent expansions with the numerical fundamental sequence at every index.
4. [BMCompare](BMCompare.lean) through [BMIntrinsic](BMIntrinsic.lean) relate local comparisons to standardness. [BMGreedy](BMGreedy.lean), [BMLocate](BMLocate.lean), and [BMOrbit](BMOrbit.lean) construct the first mismatching prefix, the last nonstandard prefix of that width, its generator, and the current copy position.
5. [BMPrepare](BMPrepare.lean) proves that both separation procedures preserve rank and establish the initial conditions. [BMDelete](BMDelete.lean), [BMHeadRank](BMHeadRank.lean), and [BMShieldRank](BMShieldRank.lean) prove rank preservation for sibling deletion, raising a block head, and projection inside a block, including the effects of the suffix and temporary separation. [BMAdvance](BMAdvance.lean) applies these facts to the executable rewrite.
6. `Reference.authorized` in [BMBook](BMBook.lean) and `Edit.book` in [BMCarry](BMCarry.lean) show that the required records remain available, including the origins of virtual external columns. This supplies the next-row constraints at every reference step.
7. [BMLabels](BMLabels.lean) through [BMWidth](BMWidth.lean) give each current column a distinct label drawn from subsets of the initial first-row ancestor chain. Let `O` be the matrix after separation, with `N` columns. Let `lᵢ` be the first-row level of column `i`, with roots at level zero. The results `Labels.bound` and `widthBound_le` bound the width at every iteration by

$$
 W(O)=\sum_{i=1}^{N}2^{\max(0,l_i-1)}\ \le\ 2^{\max(0,N-1)}.
$$

Together, `prep_sparse` in [BMPrepCount](BMPrepCount.lean) and `prepare_correct` bound the output width in terms of the original width `n` by

$$
  2^{\min\left(\binom n2,\ (n-1)\max(1,h-1)\right)}.
$$

8. [BMCode](BMCode.lean), [BMReady](BMReady.lean), and [BMLoop](BMLoop.lean) turn strict lexicographic increase into decrease of a natural-number budget. `Steps.reference` and `Steps.fast` bound the length of each run. The reference loop needs no fuel parameter or overflow branch. If a fast attempt exceeds its limit, the sparse reference algorithm restarts from the original input. `Progress.width` bounds the tentative next width by twice the current width plus one.
9. [BMNormalize](BMNormalize.lean), [BMInput](BMInput.lean), [BMConvert](BMConvert.lean), and [BMVerified](BMVerified.lean) assemble the converter. [BMExamples](BMExamples.lean) supplies independent executable regression tests.

## Correspondence with the offline page

The development name `ordinary-bms.html` refers to the page distributed as `bms-levels/index.html`.

| Page operation | Operation proved in the general package |
| --- | --- |
| `natural`, `depths`, `convert` | `decode`, `depth`, `readInput`, including rejection of skipped levels and the parent round trip |
| `locate`, `merge`, `unfold` | `standardB`, `failure`, `critical`, `generator`, `roll`, using fixed-width descent and actual expansions |
| `preparation`, `separate` | `prepare sparse` and `separate` for sparse and row-by-row scheduling |
| `external` | `external` selects the first prefix satisfying `Fits` on the fixed-width chain |
| `step(p,true)` | `advance true`, including external choices and preservation of the records |
| `step(p,false)` | `advance false`, including the join and insertion of separating columns when needed |
| General loop of `run` | `normalizeWith`. Automatic mode caps the fast width at `2^min(32,e)` for the sparse exponent `e` above and restarts on overflow. |
| `twoFormula`, `chain`, individual column queries | The general package uses its ordinary algorithm on these inputs. Separate extensions prove the compressed formulas and direct queries. |

The page merges fixed-width chains in one scan, skips intermediate search results, and caches arrays. The base Lean version searches step by step and tests the mathematical conditions directly. The theorems cover the Lean algorithm. They leave the correspondence of browser optimizations, text parsing, events, BigInt, and JavaScript memory limits outside their scope. Termination assumes unbounded resources. Actual runs can exhaust time or memory.

## Shared foundations and credits

The transitive dependencies of `FiniteDemandHostAmbient` include ten `FiniteDemand*.lean` files and `OrdinalFormal/Columns.lean`, `OrdinalFormal/ReflectionTransport.lean`, and `OrdinalFormal/ColumnRepresentation.lean`. The full list appears in [lakefile.toml](lakefile.toml).

`ReflectionTransport.lean` adapts the root-index representation module from [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/tree/1689b21131b488ec2ba2515bd630360371a2389d). It retains the original notices. The [Apache 2.0 license](1Y-Apache-2.0.txt) is included here and at the root of the ZIP. Lake obtains Mathlib and its dependencies separately.
