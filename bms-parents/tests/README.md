# Comparing the marked-parent page with Lean · [中文版](README.zh-CN.md)

Follow the [build instructions](../lean/README.md), then run these commands in `bms-parents` with Python 3.10 or later and Node.js 18 or later. No npm packages are required.

```sh
python tests/compare.py
python tests/compare.py --extended
```

Both commands extract the JavaScript used by [index.html](../index.html). They test full-width and half-width characters, row input, invalid characters, and out-of-range integers. They also run the page’s worker functions in an isolated Node context to check completion of all four built-in examples. Browser rendering and clipboard permissions are outside the tests.

For each selected height and width, [compare.py](compare.py) enumerates all matrices whose addresses point left, allowing every entry in column `i` to range over `0…i−1`. This includes invalid ancestor chains. Another 16 inputs cover empty matrices, omitted trailing zeros, out-of-range references, and two regressions for local optimizations. Each input undergoes three checks.

1. An independent Python implementation follows each parent chain to test validity.
2. The script records JavaScript acceptance, standard parent addresses, and levels. For valid inputs of height at most 2 and width at most 3 it also compares the page’s fast and reference methods.
3. The [Lean driver](CheckMarkedHtml.lean) calls `BM.Table.Parents.convert` and returns both formats for comparison with those results.

| Suite | Maximum exhaustive widths for heights 1, 2, 3, 4 | Total | Accepted | Rejected |
| --- | --- | ---: | ---: | ---: |
| Default | 5, 4, 3, 3 | 2,324 | 448 | 1,876 |
| `--extended` | 6, 5, 4, 3 | 31,268 | 3,647 | 27,621 |

The totals count test calls. Some supplementary cases coincide with enumerated matrices after zero padding. Both modes require every case to pass, including slow cases. Use `--base` and `--levels` for the marked-parent and ordinary build directories, respectively.

Finite comparisons can reveal implementation differences. The [Lean theorems](../lean/ParenVerified.lean) establish termination and rank preservation at arbitrary sizes for the Lean algorithm.
