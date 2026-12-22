# Compressed standard forms for rising chains · [中文版](README.zh-CN.md)

This extension to the [general converter](../BMVerified.lean) verifies a family whose standard width and individual columns can be computed directly. For example, `examplePlan 100` has 100 input columns and 475368975085586025561263702016 output columns. You can query the last column without enumerating any of the preceding ones.

## Verification

Run these commands in the parent directory containing `verify.py`. If the general proof has already passed and `.build/lean` is available, run only the second command. See the [general proof guide](../README.md) for first-time setup.

```sh
python verify.py
python extensions/verify_extensions.py
```

If the first command used `--output`, pass the same path to the second with `--base`. The extension builds in a fresh temporary directory. It runs 32 small cases, queries a large index for a 100-column input, and checks the axiom dependencies of four theorems.

## Recognizing a rising chain

Use absolute parent addresses starting at 1. Call the last nonzero row of a column its controlling row, taking 0 for a zero column. Suppose the matrix has `t+2` columns with `t ≥ 1`.

- Column 1 is all zeros. For each `1 ≤ j ≤ t`, the first `dⱼ` rows of column `j+1` point to column `j` and the remaining rows are zero. Require `0 < d₁ < … < dₜ`.
- Row 1 of the last column points to column `t+1`. Its controlling row is at most `d₁`, and all its parent addresses must be valid.

Let `bⱼ` count occurrences of address `j+1` in the last column and set `sⱼ = b₀ + … + bⱼ₋₁`. Let `f` count the indices `1 ≤ j < t` satisfying either condition below.

1. `sⱼ = 0` and `bⱼ > 0`.
2. `sⱼ ≥ 2` and `bⱼ₋₁ > 0`.

The standard form has **exactly 3 × 2ᶠ columns**. A query recurses only into the branch containing the requested position. [RisePlan.lean](RisePlan.lean) defines the branching conditions and the address calculation.

## Theorems

| Theorem | Result |
| --- | --- |
| [recognize_iff](RiseRecognize.lean) | On a valid parent matrix, recognition succeeds exactly when the recovered valid parameters reconstruct the input. |
| [formula_correct](RiseVerified.lean) | Inputs satisfying the parameter conditions can be recovered from their levels. The formula gives the unique equal-rank standard matrix, its exact width, and the parents and levels at each valid position. |
| [query_correct](RiseVerified.lean) | For a recognized level matrix, each column query agrees with every general conversion method. |
| [exponential](RiseVerified.lean) | For every `n ≥ 4` there is a valid input with `2n−5` rows and `n` columns whose standard form has exactly `3 × 2^(n−3)` columns. |

The last theorem bounds the length of a fully written output from below. Compressed queries may be much faster. These four theorems cover the Lean rising-chain formula. The JavaScript implementation, browser interactions, and two-row family are outside their scope.
