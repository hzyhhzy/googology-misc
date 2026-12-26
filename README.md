# Googology Miscellany · [中文版](README.zh-CN.md)

Algorithms, examples, and proofs in googology. Each project includes instructions for checking the results.

| Topic | Result | Resources |
| --- | --- | --- |
| [BMS with unrestricted parents](bms-free/README.md) | Three input modes. The unrestricted solver covers every two-row matrix through six columns and reports unresolved cases without returning a candidate. | [Three-mode converter](bms-free/index.html) · [Results and limitations](bms-free/README.md#coverage) · [Proof notes in Chinese](bms-free/proofs/README.md) |
| [BM4 normalization at arbitrary height](bms-levels/README.md) | Find the unique standard matrix with the same height and rank as a valid BM4 level matrix. | [Offline converter](bms-levels/index.html) · [Lean 4 proof](bms-levels/lean/README.md) |
| [BMS with marked parents](bms-parents/README.md) | Parents may skip nearer candidates. Each positive address above the first row must lie on the previous row’s ancestor chain. | [Offline converter](bms-parents/index.html) · [Lean 4 proof](bms-parents/lean/README.md) |
| [SCG and SSCG](scg/README.md) | Both have maximal order type $\alpha=\psi_0(\Omega_\omega\cdot(\Omega_3+1))$ and the same growth rate as $F_\alpha$. | [Precise bounds](scg/DETAILS.md) · [Lean 4 proof](scg/lean/README.md) |
| [Last digits of SCG and SSCG](scg/digits/README.md) | For $n\ge3$, both have residue $1744155642-n$ modulo $10^{10}$. | [Paper proof and 100 digits](scg/digits/README.md) · [Python calculator](scg/digits/digits.py) |

To use a converter, download its HTML file and open it in a browser. GitHub’s preview shows the source. The interfaces are in Chinese, and the English guides identify the controls by their on-screen labels.
