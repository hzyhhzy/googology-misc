# SCG、SSCG 与快速增长层级 · [English](DETAILS.md)

[主结论](README.zh-CN.md) · [Lean 证明与复核](lean/README.zh-CN.md)

## “同阶”的含义

把 $f\asymp_{\mathrm{FGH}}g$ 定义为存在**固定的自然数** $k$，使得对所有 $n\ge 1$ 都有

$$
f(n)<g(F_k(n)),\qquad g(n)<f(F_k(n)).
$$

也就是说，允许用快速增长层级的某个固定有限层放缩输入后，两个函数能互相控制。这里的放缩可以超过常数倍或线性变换，结论不涉及通常的 $\Theta$ 估计。Lean 中的定义见 [`SameGrowth`](lean/SCGResults.lean)。

对[主结论](README.zh-CN.md)中的 $\alpha$，两个图函数可以共用同一个 $k$。具体地，[`fgh_strict_bounds`](lean/HardyGM/SCGFast.lean) 与 [`simple_le`](lean/HardyLengths.lean) 给出

$$
\begin{aligned}
F_\alpha(n)&<\mathrm{SSCG}(F_k(n)) &&(n\ge 0),\\
\mathrm{SSCG}(n)&\le \mathrm{SCG}(n) &&(n\ge 0),\\
n+\mathrm{SCG}(n)&< F_\alpha(F_k(n)) &&(n\ge 1).
\end{aligned}
$$

把三条不等式合成一条，就得到连 $n=0$ 也适用的 [`fgh_sandwich`](lean/HardyGM/SCGFast.lean)。

$$
F_\alpha(n)<\mathrm{SSCG}(F_k(n))
\le\mathrm{SCG}(F_k(n))<F_\alpha(F_k(F_k(n))).
$$

## 保持图函数输入不变的上下界

[`fgh_sqrt_bounds`](lean/HardyGM/SCGSquare.lean) 给出与 $n$ 无关的常数 $d\in\mathbb N$。令

$$
r(n)=\max\!\left(0,\left\lfloor\frac{\sqrt n}{94}\right\rfloor-43\right).
$$

对每个自然数 $n$，包括零，都有

$$
\begin{aligned}
F_\alpha(r(n))&<\mathrm{SSCG}(n)\le\mathrm{SCG}(n),\\
n+\mathrm{SCG}(n)&<F_\alpha\!\left(F_3\!\left(d(n+1)^{16}\right)\right).
\end{aligned}
$$

下界来自 [`fgh_square`](lean/HardyGM/SCGSquare.lean)。只要 $(94(n+43))^2\le m+1$，就有 $F_\alpha(n)<\mathrm{SSCG}(m)$。特别地，$n\ge20$ 时可取 $m=F_2(n)$，要包含全部 $n\ge0$ 则可取 $m=F_2(n+20)$。

如果想把有限层数写死，[`fgh_four`](lean/HardyGM/SCGFast.lean) 给出常数 $C$，使得对所有 $n\ge0$ 都有

$$
F_\alpha(n)<\mathrm{SSCG}(F_4(n+C))
\le\mathrm{SCG}(F_4(n+C))<F_\alpha(F_4(F_4(n+C))).
$$

[`fgh_three`](lean/HardyGM/SCGFast.lean) 还允许统一取第 3 层。此时 $C$ 可以不同，最右侧的内层输入多加 1。

$$
F_\alpha(n)<\mathrm{SSCG}(F_3(n+C))
\le\mathrm{SCG}(F_3(n+C))<F_\alpha(F_3(F_3(n+C+1))).
$$

上述定理证明了 $k,d,C$ 的存在性。常数与有限层数是否最优，还没有证明。

## 图与序型的约定

考虑度数至多为 3 的有限无向图，允许孤立点和不连通图。SCG 可以有重边和环，每个环贡献两度。SSCG 只用简单图。若 $G$ 的某个细分同构于 $H$ 的子图，就记作 $G\preceq H$。定义见[图的编码](lean/SCGGraph.lean)和[细分刻画](lean/SCGSubdivision.lean)。

若对任意 $i<j$ 都有 $G_i\not\preceq G_j$，则称 $G_1,\ldots,G_\ell$ 为坏序列。函数在 $n$ 处的值是满足 $|V(G_i)|\le n+i$ 的坏序列的最大长度 $\ell$，所以第一张图至多有 $n+1$ 个顶点。[HardyLengths.lean](lean/HardyLengths.lean) 证明长度有限且能达到最大值。[GM/Hardy.lean](lean/GM/Hardy.lean) 给出无额外假设的函数定义 `lengthSCG` 和 `lengthSSCG`。

求**最大序型**时去掉图的大小限制。把互相可嵌入的图视为同一类，考虑所得偏序的所有良序线性扩张，取其序型的最大值。[`maximal_answer`](lean/GM/OrderType.lean) 证明两种图的最大值均能取到，且各自等于[无大小限制的坏序列树](lean/SCGNext.lean)在根处的秩。

## 序数和基本列

令 $M$ 为[简介](README.zh-CN.md)中的 13 列矩阵。它的值取 BM4 中严格小于 $M$ 的前段的序型。[`answer`](lean/GM/Exact.lean) 逐列核对该矩阵，并证明

$$
o(\mathrm{SCG})=o(\mathrm{SSCG})=|M|_{\mathrm{BM4}}
=\psi_0\!\left(\Omega_\omega\cdot(\Omega_3+1)\right)=\alpha.
$$

在[原版 BM4 换算器](../bms-levels/README.zh-CN.md)中选择“按列输入”和“原版数值”，粘贴下面这串用逗号分隔各行数值的矩阵。标准化后矩阵保持不变。

```text
(0,0,0)(1,1,1)(2,1,0)(1,1,0)(2,2,1)(3,2,0)(2,2,0)(3,3,1)(4,3,0)(3,3,0)(4,4,1)(5,3,0)(4,4,1)
```

[同时坍缩函数](lean/SCGPsi.lean)取 $\Omega_0=1$。当 $0<i\le\omega$ 时，$\Omega_i$ 为基数 $\aleph_i$ 的初始序数。[闭包](lean/SCGGenerate.lean) $C_i(\beta)$ 从所有小于 $\Omega_i$ 的序数出发，对加法封闭。当 $j\le\omega$、$x<\beta$、$x\in C_i(\beta)$ 且 $x\in C_j(x)$ 时，加入 $\psi_j(x)$。令 $\psi_i(\beta)$ 为 $C_i(\beta)$ 遗漏的最小序数。端点满足 [$\omega^\alpha=\alpha$](lean/SCGEpsilon.lean)。

快速增长层级采用下式。括号内的上标表示迭代次数，$\lambda$ 表示非零极限序数。

$$
F_0(x)=x+1,\qquad
F_{\beta+1}(x)=F_\beta^{(x+1)}(x),\qquad
F_\lambda(x)=F_{\lambda[x]}(x).
$$

基本列从下标 0 开始。[`endpoint_array` 和 `step_array`](lean/HardyGM/NativeFGH.lean) 分别证明，矩阵 $M$ 的首次展开和后续各非零步骤都与 BM4 数组的实际操作 `expand x` 一致。同一文件还证明了零、后继和极限三种情形的递推式。[`finite_level`](lean/HardyGM/NativeLeft.lean) 证明上下界中使用的有限层就是该层级的相应项。
