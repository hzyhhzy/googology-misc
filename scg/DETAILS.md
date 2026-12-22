# SCG and SSCG in the fast-growing hierarchy · [中文版](DETAILS.zh-CN.md)

[Main result](README.md) · [Lean proof and verification](lean/README.md)

## What “same growth rate” means

Write $f\asymp_{\mathrm{FGH}}g$ if there is **one fixed natural number** $k$ such that for every $n\ge 1$,

$$
f(n)<g(F_k(n)),\qquad g(n)<f(F_k(n)).
$$

Thus each function dominates the other after a change of input by a fixed finite level of the fast-growing hierarchy. The comparison allows more than constant factors or linear changes of input. It makes no claim of ordinary big-$\Theta$ equivalence. This is [`SameGrowth`](lean/SCGResults.lean).

For the ordinal $\alpha$ in the [main result](README.md), the same $k$ works for both graph functions. In fact, [`fgh_strict_bounds`](lean/HardyGM/SCGFast.lean) and [`simple_le`](lean/HardyLengths.lean) give

$$
\begin{aligned}
F_\alpha(n)&<\mathrm{SSCG}(F_k(n)) &&(n\ge 0),\\
\mathrm{SSCG}(n)&\le \mathrm{SCG}(n) &&(n\ge 0),\\
n+\mathrm{SCG}(n)&< F_\alpha(F_k(n)) &&(n\ge 1).
\end{aligned}
$$

The following single chain holds even at $n=0$. It is [`fgh_sandwich`](lean/HardyGM/SCGFast.lean).

$$
F_\alpha(n)<\mathrm{SSCG}(F_k(n))
\le\mathrm{SCG}(F_k(n))<F_\alpha(F_k(F_k(n))).
$$

## Bounds at the original input

[`fgh_sqrt_bounds`](lean/HardyGM/SCGSquare.lean) gives a constant $d\in\mathbb N$ independent of $n$. Put

$$
r(n)=\max\!\left(0,\left\lfloor\frac{\sqrt n}{94}\right\rfloor-43\right).
$$

For every natural number $n$, including zero,

$$
\begin{aligned}
F_\alpha(r(n))&<\mathrm{SSCG}(n)\le\mathrm{SCG}(n),\\
n+\mathrm{SCG}(n)&<F_\alpha\!\left(F_3\!\left(d(n+1)^{16}\right)\right).
\end{aligned}
$$

The lower bound comes from [`fgh_square`](lean/HardyGM/SCGSquare.lean). It suffices that $(94(n+43))^2\le m+1$ to get $F_\alpha(n)<\mathrm{SSCG}(m)$. In particular, $m=F_2(n)$ works for $n\ge20$ and $m=F_2(n+20)$ works for all $n\ge0$.

To use one explicit finite level throughout, [`fgh_four`](lean/HardyGM/SCGFast.lean) gives a constant $C$ such that for all $n\ge0$,

$$
F_\alpha(n)<\mathrm{SSCG}(F_4(n+C))
\le\mathrm{SCG}(F_4(n+C))<F_\alpha(F_4(F_4(n+C))).
$$

[`fgh_three`](lean/HardyGM/SCGFast.lean) also allows level 3, with a possibly different $C$ and an extra unit in the innermost argument on the right.

$$
F_\alpha(n)<\mathrm{SSCG}(F_3(n+C))
\le\mathrm{SCG}(F_3(n+C))<F_\alpha(F_3(F_3(n+C+1))).
$$

The proofs establish existence of $k,d,C$. They do not specify optimal constants or show that the finite levels are minimal.

## Graph conventions

Use finite undirected graphs of maximum degree at most three, allowing disconnected graphs and isolated vertices. SCG permits parallel edges and loops, each loop contributing two to the degree. SSCG uses simple graphs. Write $G\preceq H$ when some subdivision of $G$ is isomorphic to a subgraph of $H$. See the [graph encoding](lean/SCGGraph.lean) and [subdivision characterization](lean/SCGSubdivision.lean).

A sequence $G_1,\ldots,G_\ell$ is bad if $G_i\not\preceq G_j$ whenever $i<j$. The graph function at $n$ is the maximum length $\ell$ subject to $|V(G_i)|\le n+i$. The first graph may therefore have $n+1$ vertices. [HardyLengths.lean](lean/HardyLengths.lean) proves finiteness and attainment. [GM/Hardy.lean](lean/GM/Hardy.lean) supplies the closed definitions `lengthSCG` and `lengthSSCG`.

For the **maximal order type**, remove the size restrictions. Identify mutually embeddable graphs, then take the largest order type of a well-order extending the resulting partial order. [`maximal_answer`](lean/GM/OrderType.lean) proves that the maximum is attained and equals the [rank of the unrestricted bad-sequence tree](lean/SCGNext.lean) at its root in each case.

## Ordinal and fundamental sequences

Let $M$ be the 13-column matrix on the [main page](README.md). Its value is the order type of the strict initial segment below $M$ in BM4. [`answer`](lean/GM/Exact.lean) checks the literal columns and proves

$$
o(\mathrm{SCG})=o(\mathrm{SSCG})=|M|_{\mathrm{BM4}}
=\psi_0\!\left(\Omega_\omega\cdot(\Omega_3+1)\right)=\alpha.
$$

To check the matrix in the [ordinary BM4 converter](../bms-levels/README.md), select 按列输入 (columns) and 原版数值 (ordinary levels). Use commas between the three entries of each column. Normalization leaves this matrix unchanged.

```text
(0,0,0)(1,1,1)(2,1,0)(1,1,0)(2,2,1)(3,2,0)(2,2,0)(3,3,1)(4,3,0)(3,3,0)(4,4,1)(5,3,0)(4,4,1)
```

The [simultaneous collapse](lean/SCGPsi.lean) uses $\Omega_0=1$. For $0<i\le\omega$, $\Omega_i$ is the initial ordinal of cardinality $\aleph_i$. The [closure](lean/SCGGenerate.lean) $C_i(\beta)$ starts with all ordinals below $\Omega_i$ and is closed under addition. It includes $\psi_j(x)$ whenever $j\le\omega$, $x<\beta$, $x\in C_i(\beta)$, and $x\in C_j(x)$. Then $\psi_i(\beta)$ is the least ordinal omitted by $C_i(\beta)$. The endpoint satisfies [$\omega^\alpha=\alpha$](lean/SCGEpsilon.lean).

The hierarchy uses the following convention. The superscript in parentheses denotes iteration, and $\lambda$ is a nonzero limit ordinal.

$$
F_0(x)=x+1,\qquad
F_{\beta+1}(x)=F_\beta^{(x+1)}(x),\qquad
F_\lambda(x)=F_{\lambda[x]}(x).
$$

Indices start at zero. The proofs of [`endpoint_array` and `step_array`](lean/HardyGM/NativeFGH.lean) identify the first expansion of $M$ and every subsequent nonzero step with the actual BM4 array operation `expand x`. The same file proves the zero, successor, and limit equations. [`finite_level`](lean/HardyGM/NativeLeft.lean) identifies the finite levels used in the bounds with this hierarchy.
