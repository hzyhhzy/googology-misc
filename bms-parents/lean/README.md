# Lean 4 proof of normalization with marked parents · [中文版](README.zh-CN.md)

[ParenVerified.lean](ParenVerified.lean) provides an executable interface from absolute parent addresses to a standard matrix. For any `P : BM.Table h` and `m : P.Marked`, put `Q := Parents.normalize P m`. The theorem `BM.Table.Parents.normalize_correct` in [ParenNormalize.lean](ParenNormalize.lean) establishes the following facts.

- `Q.Standard` holds. Actual expansions from a diagonal matrix of the same height reach `Q`.
- `rho Q = rho P`, where `rho` is the [well-founded rank of expansion](../../bms-levels/lean/BMAcc.lean).
- `Q.Ordinary` holds. The output satisfies the ordinary nearest-parent rule and converts losslessly to levels.
- `Q.n ≤ 2^(P.seed.n-1)`. Positive height and width also give `Q.n ≤ 2^((P.n-1)*h)`.
- For any standard matrix `S` of the same height, `rho S = rho P` implies `S = Q`.

`Parents.normalize_fixed` proves that the input stays unchanged exactly when it is already standard. For ordinary inputs, `Parents.normalize_ordinary` proves agreement with all ordinary evaluation methods.

## Verification

Use Lean `v4.33.1`, Mathlib revision `eba3d887fc52c98627f4b81507c0efc3096e91b9`, and Python 3.10 or later. Keep `bms-levels` and `bms-parents` side by side. After installing the toolchain and Git, run this command here.

```sh
python verify.py --setup
```

The script uses the [ordinary Lake configuration](../../bms-levels/lean/lakefile.toml) to rebuild 13 shared and 175 ordinary modules, then 338 marked-parent modules. Omit `--setup` when the Mathlib cache is available. The shared dependencies may emit deprecation warnings. BM and Paren modules treat warnings as errors. The ordinary project checks 23 axiom reports, and [ParenAudit.lean](ParenAudit.lean) checks 29 more. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The [examples](ParenExamples.lean) include 15 input/output checks and four tests with different attempt limits.

The default output directories are `../../bms-levels/lean/.build/lean` for ordinary modules and `.build/lean` here for marked parents. If the ordinary build has already passed at the same revision, run `python verify.py --reuse-levels`. Set the two directories with `--levels` and `--output`, and the compiler with `--lean`. Use `--jobs 1` to reduce peak memory during the ordinary rebuild. The [ordinary guide](../../bms-levels/lean/README.md) documents the shared proofs and licenses.

## Usage

After a default build, supply a JSON array of columns on each line of standard input. This command works in PowerShell and common Unix shells.

```sh
echo '[[],[1],[2],[3,1]]' | python run.py
```

A valid input returns a pair of matrices, first standard parent addresses and then the corresponding levels. Invalid input returns `null`. This example yields `[[[0,0],[1,1]],[[0,0],[1,1]]]`. The [Lean driver](../tests/CheckMarkedHtml.lean) can process many lines in a single run.

In Lean, call the column interface directly.

```lean
import ParenVerified
open BM.Table

#eval Parents.columns [[],[1],[2],[3,1]]
-- some [[0, 0], [1, 1]]
#eval Parents.columns [[],[1],[2,2],[2,1],[2,2]] .numbers
-- some [[0, 0], [1, 1], [2, 2]]
#eval Parents.columns [[],[],[2],[3,1]]
-- none
```

`Parents.columns` defaults to `.parents`. Each inner list is a column, padded with zeros in higher rows. `Parents.read h n f` and `Parents.convert h n f` take a height, a width, and a cell function. Actual rows and columns start at 1. Internally, row 0 is the predecessor chain and column 0 means no parent. The external interface rejects zero height and zero width. Internal matrices can be empty.

In [ParenRead.lean](ParenRead.lean), `Input` checks addresses cell by cell so that an out-of-range address cannot silently turn into a zero. `convert_accept` characterizes the domain, `convert_iff` specifies the returned matrix, and `convert_result` proves nonemptiness, the width bound, and the ordinary round trip in both formats. `columns_iff` gives the full list-interface specification.

## Proof outline

### 1. Expansion and standard matrices

`Table h` requires only that addresses point strictly left. `P.Marked` requires each positive `p(i,r+1)` to be reachable from `p(i,r)` along row `r`, allowing nearer candidates to be skipped. `P.Ordinary` additionally requires that nearest-smaller searches on the row depths reconstruct the original matrix.

[ParenRank.lean](ParenRank.lean) proves well-foundedness and unique existence of a standard representative for all leftward addresses. The executable algorithm works with finite matrices and never needs to compute ordinal ranks. The proofs write `≈ʳ` for equal expansion rank and `≺ₗ` for strict lexicographic order by column, then row.

### 2. Reference preprocessing and local rewrites

[`seedPass`](ParenPlantAt.lean) visits the original columns from right to left. For each `a`, let `incoming a` be the highest row of any direct reference to that column, or 0 if none exists. Separation inserts a column after `a` and redirects addresses only within a specified interval. [`Fence.rank`](ParenSplit.lean) proves rank preservation for a single separation. [`Marked.seed_spec`](ParenSeedPass.lean) proves it for the whole preprocessing pass and gives its exact width.

```text
N = n + ∑_{1 ≤ a < n} max(incoming(a) − 1, 0).
```

Thus `N ≤ n+(n−1)(h−1)`. The loop stops as soon as the matrix is standard. Otherwise, [`Focus.find`](ParenCrack.lean) locates the last column `x` of the first nonstandard prefix. The preceding `x−1` columns form a standard matrix. [`markedStep`](ParenMarkedStep.lean) reads only the current matrix.

| Case | Executable branch and proof |
| --- | --- |
| The first row skips a nearer candidate | [`Crack.run`](ParenLop.lean) identifies a deletable interval, first raising a parent address if necessary. [`Crack.raisedRank`](ParenUse.lean) compares the ranks before and after the edit. |
| A higher row skips a parent | [`Skip.find`](ParenSkip.lean) locates the mismatch and the skipped column. [`skipPlan`](ParenOpening.lean) distinguishes the active, direct return, inherited, and weak prefix cases. |
| The weak prefix is standard | [`ReturnCase`](ParenReturnCase.lean) records final segment and suffix conditions. [`ReturnCase.progress`](ParenReturnAt.lean) proves that the rewrite preserves validity and rank while strictly increasing lexicographic order. |
| The source is an ordinary prefix or a lowered projection | [`GateInput.source`](ParenOpening.lean) determines the generator. [`gateStep`](ParenGateEdit.lean) handles sibling deletion, root merging, and projection. |

`Tended.step` proves that some rule applies to each nonstandard matrix satisfying the induction hypotheses. `Change.progress` collects validity, rank preservation, and strict progress for each rule.

### 3. Termination from a width bound

A strictly increasing lexicographic order alone permits infinite runs when width is unbounded. The proof assigns two natural numbers to each column. The value `f i` records the end of its interval, and `c i` records its inherited position. These witnesses exist only in the proof.

- [`Tended`](ParenTended.lean) constrains first-row paths, local comparisons in higher rows, and [higher-row references from outside an interval and final segments](ParenWatch.lean). [`Bed`](ParenBed.lean) packages these conditions for transfer between intervals.
- [`Palette`](ParenSeats.lean) requires nondecreasing position labels in `1…N`. A run of label `k` has length at most `2^max(N−k−1,0)`. An interval can contain several labels. Columns that repeat a label past the end of its interval must be auxiliary columns with no later users. `Seats.bound` proves the total width bound by induction on suffixes.
- [`Marked.seed_state`](ParenInBounds.lean) establishes the initial state. [`OpenEdit.state`](ParenWeakState.lean) and [`GateEdit.state`](ParenPoolState.lean) handle the two kinds of rewrite. `InBounds.next` proves both the invariant for the new state and progress in one step.

Set `W=2^(N−1)`. With height and width bounded, a finite alphabet suffices to encode every matrix. The [`budget`](../../bms-levels/lean/BMCode.lean) decreases as lexicographic order increases. [`markedLoop`](ParenMarkedLoop.lean) uses it as the termination measure. `MarkedSteps.sound` bounds the rewrite count by the difference between initial and final budgets. A width bound alone does not establish a single-exponential time bound.

### 4. Bounded attempts and fallback

[`tryStep`](ParenTryStep.lean) tests local conditions before preprocessing. [`tryLanding`](ParenTryReturn.lean) and [`tryGate`](ParenTryGate.lean) check only the reference constraints needed for the current rewrite. When an incoming higher-row edge blocks a step, the program can separate just the affected column. [`fuseGap_ok`](ParenMarkedTrial.lean) permits removal of a temporary column when the two separations match cell by cell. Once ordinary validity is restored, the algorithm can call the ordinary normalizer.

The fast method remembers the matrix before separation. If a state repeats, a condition fails, or the attempt limit expires, `preparedRun` starts from the original input. `markedTrial_correct` proves that every successful attempt returns a standard matrix of equal rank. By uniqueness, [`withLimit_eq`](ParenNormalize.lean) proves agreement for every attempt limit. Zero forces the reference method and the default is 4096. The reference width bound applies only to the reference run.

## Scope

The Lean theorems cover the Lean program. The JSON driver, page parser, JavaScript implementation, and user interface have [separate tests](../tests/README.md). For leftward addresses that violate the higher-row ancestor requirement, the repository includes a [restart lemma at a join](ParenOpen.lean) and [one concrete example](ParenLoose.lean). Such matrices fall outside the accepted domain of `Parents.columns`.
