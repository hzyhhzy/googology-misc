# Googology 杂集 · [English](README.md)

按题目收集大数研究中的算法、例子和证明。每个题目都有独立目录，使用方法和复核步骤见各自的说明。

| 题目 | 内容 | 入口 |
| --- | --- | --- |
| [任意连接 BMS 标准化](bms-free/README.zh-CN.md) | 支持标记层级、满足祖先条件的标记父项、任意标记父项。第三种模式已算通两行至六列，缺少完整推导时显示“尚未解决” | [三模式离线换算器](bms-free/index.html) · [阶段总结](bms-free/README.zh-CN.md) · [证明目录](bms-free/proofs/README.md) |
| [任意行 BMS 标准化](bms-levels/README.zh-CN.md) | 求原版 BM4 标记层级表的唯一同高等秩标准式 | [离线换算器](bms-levels/index.html) · [Lean 4 证明](bms-levels/lean/README.zh-CN.md) |
| [标记父项 BMS 标准化](bms-parents/README.zh-CN.md) | 父地址允许跳过更近候选，高行正地址须在上一行的祖先链上 | [离线换算器](bms-parents/index.html) · [Lean 4 证明](bms-parents/lean/README.zh-CN.md) |
| [SCG 与 SSCG](scg/README.zh-CN.md) | 共同的最大序型为 $\alpha=\psi_0(\Omega_\omega\cdot(\Omega_3+1))$，增长率均与 $F_\alpha$ 同阶 | [具体上下界](scg/DETAILS.zh-CN.md) · [Lean 4 证明](scg/lean/README.zh-CN.md) |
| [SCG 与 SSCG 的末位](scg/digits/README.zh-CN.md) | $n\ge3$ 时两者模 $10^{10}$ 均同余于 $1744155642-n$ | [纸面证明与末 100 位](scg/digits/README.zh-CN.md) · [Python 计算器](scg/digits/digits.py) |

使用换算器只需下载对应的 HTML 文件，用浏览器打开。GitHub 的文件预览会显示源码。
