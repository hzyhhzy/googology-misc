# Lean 4 proofs for SCG and SSCG · [中文版](README.zh-CN.md)

Start with [`SCG.GMT.results`](SCGResults.lean). It combines the two attained maximal order types, the order type below the BM4 matrix, the explicit collapse, and the growth comparison with the native BM4 fast-growing hierarchy.

[Main result](../README.md) · [Definitions and precise bounds](../DETAILS.md)

## Verification

Install Git, Python 3.10 or later, and Lean **v4.36.0** with Lake. The two BMS converters in the repository use a different toolchain. Run these commands from the repository root.

```sh
cd scg/lean
python verify.py --setup
```

[`verify.py`](verify.py) checks [SHA256SUMS](SHA256SUMS), fetches the pinned sources into `.deps/`, obtains the required Mathlib cache with Lake, and invokes Lean in dependency order. It builds **3,734 modules** from source, comprising 2,586 GraphMinor modules, 12 BM4 foundation modules, and 1,136 modules here. Mathlib and its supporting libraries use their caches. The graph-minor challenge stubs are outside the import graph.

The final module prints 21 named axiom reports. The script requires all of them and rejects anything outside `propext`, `Classical.choice`, and `Quot.sound`. It also checks the axiom reports emitted by intermediate modules. A successful run ends with `OK.` and a summary.

| Goal | Command in `scg/lean` |
| --- | --- |
| Rebuild from source with dependencies already installed | `python verify.py` |
| Continue an interrupted build using trusted local artifacts | `python verify.py --resume` |
| Reduce memory use | `python verify.py --jobs 1` |
| Check the source checksums without compiling | `python verify.py --check-files` |

A clean build can take several hours. The default is two concurrent Lean processes. The output directory is `.build/lean`. Use `--output` to change it, `--verbose` for compiler messages, and `--lean` to select a compiler. For an existing installation, `--graph-minor` and `--bm4` accept the two repository roots. Their checked-out revisions must match the pins below. The GraphMinor checkout supplies the Mathlib package directory. The optional `--resume` checks source and dependency timestamps and always recompiles `SCGResults.lean`. Use a fresh output directory for an independent audit.

Some modules use names retained for compatibility with earlier Lean versions. With `--verbose` you may see deprecation and linter warnings. Compilation errors, proof placeholders, and unexpected axioms fail the check.

## Finding a theorem

Names in the first column are in `SCG.GMT` unless fully qualified.

| Declaration | What it checks |
| --- | --- |
| [`answer`](GM/Exact.lean) | The 13 literal columns, equality of the graph ranks, the strict BM4 initial segment, and the collapse |
| [`maximal_answer`](GM/OrderType.lean) | Both graph orders have a well-ordered linear extension attaining this rank |
| [`SCG.Hardy.Native.endpoint_array` and `step_array`](HardyGM/NativeFGH.lean) | The arrays used by the recursion agree with actual BM4 expansions |
| [`both_growth`](SCGResults.lean) | Each graph function and $F_\alpha$ dominate one another under a fixed finite-level change of input |
| [`fgh_strict_bounds`, `fgh_sandwich`, `fgh_three`, `fgh_four`](HardyGM/SCGFast.lean) | The common finite level, the all-input comparison, and the explicit level 3 and 4 variants |
| [`fgh_square` and `fgh_sqrt_bounds`](HardyGM/SCGSquare.lean) | The quadratic input sufficient for the lower bound and the two bounds at the original graph input |
| [`scg_sandwich`](HardyGM/SCGSandwich.lean) | The corresponding comparison with the Hardy hierarchy |

## Proof outline

1. **Graph order.** [SCGGraph](SCGGraph.lean) uses three ports per vertex. Pairing ports describes edges and leaves unused ports fixed. [SCGSubdivision](SCGSubdivision.lean) proves that the resulting embedding relation agrees with subdivision containment. [GM/WellFounded](GM/WellFounded.lean) and [GM/Unconditional](GM/Unconditional.lean) establish well-foundedness of the bad-sequence trees and equality of their root ranks.
2. **BM4 and the lower bound.** [SCGMatrix](SCGMatrix.lean) verifies that actual expansions generate the matrix. [SCGNative](SCGNative.lean) identifies the strict initial segment with an order on forests, and [SCGEndpointValue](SCGEndpointValue.lean) computes its collapse. [SCGSlices](SCGSlices.lean) gives cofinal slices. [SCGRelayBound](SCGRelayBound.lean) encodes them by graphs so that an embedding implies the corresponding comparison of source terms.
3. **Upper bound.** [SCGOrdinalCuts](SCGOrdinalCuts.lean) reduces the claim to bounding the rank of simple graphs excluding a $K_p$ minor for each $p\ge5$. For each such $p$, some $n$ gives a bound of $\psi_0(\Omega_\omega\cdot\Omega_3+\Omega_{n+1})$. These bounds are [cofinal below the endpoint](SCGEpsilon.lean). [GM/PlanarGoal](GM/PlanarGoal.lean) handles the reduction to the planar case. [GM/ThinSharp](GM/ThinSharp.lean) separates bounded exceptions from reusable labels. [GM/GlobeBound](GM/GlobeBound.lean) handles the sphere and [GM/Exact](GM/Exact.lean) combines both inequalities.
4. **Attaining the maximum.** [GM/Interval](GM/Interval.lean) finds entire blocks of codes whose graphs contain a given graph. [GM/FullCopy](GM/FullCopy.lean) joins these blocks into a single encoding of the whole ordinal. [GM/GraphClasses](GM/GraphClasses.lean) represents mutual-embedding classes by principal lower sets. [GM/Maximize](GM/Maximize.lean) imposes the order of the codes and extends it to a well-order.
5. **Length lower bound.** [NativePack](HardyGM/NativePack.lean) encodes pending recursive calls as trees. [NativeUnroll](HardyGM/NativeUnroll.lean) extracts a strictly decreasing sequence even when a successor creates several calls. [DirectLower](HardyGM/DirectLower.lean) turns it into a bad sequence of simple graphs and bounds the first vertex allowance by $(94(n+43))^2$.
6. **Length upper bound.** [NativeRoute](HardyGM/NativeRoute.lean) compares a controlled descent with BM4 recursion. One iteration covers the size of the next term and the next iteration continues the descent. [SCGHeight](HardyGM/SCGHeight.lean) and [NativePolynomial](HardyGM/NativePolynomial.lean) bound the required tower height by $d(n+1)^{16}$. [SCGNativeBounds](HardyGM/SCGNativeBounds.lean) gives the bound for the maximum length. [SCGRescale](HardyGM/SCGRescale.lean) and [SCGFast](HardyGM/SCGFast.lean) put both directions on a common finite scale.

## Sources and licenses

- [mahdi-jfri/GraphMinor](https://github.com/mahdi-jfri/GraphMinor/tree/6b9cb9ddc400e857e358d92034f1211eb2ca7bee) at `6b9cb9ddc400e857e358d92034f1211eb2ca7bee`. Adapted modules identify the original sources. The [Apache 2.0 license](GM/LICENSE-GraphMinor) is included.
- [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) at `fd800eccc0d345f9d23dddbe86781d92c0de86b0` supplies the BM4 definitions and lemmas.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies follow the [GraphMinor manifest](https://github.com/mahdi-jfri/GraphMinor/blob/6b9cb9ddc400e857e358d92034f1211eb2ca7bee/lake-manifest.json).
