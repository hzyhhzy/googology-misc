# SCG 与 SSCG · [English](README.md)

在拓扑嵌入下，SCG 和 SSCG 的最大序型相同。

$$
\alpha=o(\mathrm{SCG})=o(\mathrm{SSCG})
=\psi_0\!\left(\Omega_\omega\cdot(\Omega_3+1)\right).
$$

用 BMS（BM4）表示 $\alpha$，每对括号是一列。

```text
(000)(111)(210)(110)(221)(320)(220)(331)(430)(330)(441)(530)(441)
```

取 BM4 的原生基本列，**SCG 和 SSCG 的增长率都与 $F_\alpha$ 同阶**。

[同阶的定义与具体上下界](DETAILS.zh-CN.md) · [Lean 4 总定理](lean/SCGResults.lean) · [证明路线与复核步骤](lean/README.zh-CN.md)

## 末 10 位

按计入空图的约定，对 $n\ge3$ 有

$$
\mathrm{SCG}(n)\equiv\mathrm{SSCG}(n)\equiv1744155642-n\pmod{10^{10}}.
$$

特别地，**SCG(3) 与 SSCG(3) 的末 10 位都是 1744155639**。两种函数都可以写成 $2f^q(s)-n-6$，其中 $f(z)=3\cdot2^{z-1}$，$f^q$ 表示迭代 $q$ 次，$s\in\{3,4,6\}$。迭代 11 次后末 10 位就已稳定，因此无需知道各自的确切塔高。

这部分有独立的纸面证明，尚未用 Lean 形式化。

[证明、小输入和末 100 位](digits/README.zh-CN.md) · [Python 计算器](digits/digits.py) · [有限检查](digits/check.py)
