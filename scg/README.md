# SCG and SSCG · [中文版](README.zh-CN.md)

Under topological embedding, SCG and SSCG have the same maximal order type.

$$
\alpha=o(\mathrm{SCG})=o(\mathrm{SSCG})
=\psi_0\!\left(\Omega_\omega\cdot(\Omega_3+1)\right).
$$

In BMS (BM4), $\alpha$ is the following matrix, with one column per pair of parentheses.

```text
(000)(111)(210)(110)(221)(320)(220)(331)(430)(330)(441)(530)(441)
```

With the native BM4 fundamental sequences, **SCG and SSCG both grow at the same rate as $F_\alpha$**.

[Meaning of “same rate” and precise bounds](DETAILS.md) · [Main Lean theorem](lean/SCGResults.lean) · [Proof outline and verification](lean/README.md)

## Last 10 digits

Counting the empty graph, for $n\ge3$ we obtain

$$
\mathrm{SCG}(n)\equiv\mathrm{SSCG}(n)\equiv1744155642-n\pmod{10^{10}}.
$$

In particular, **SCG(3) and SSCG(3) both end in 1744155639**. Each value has the form $2f^q(s)-n-6$ for $f(z)=3\cdot2^{z-1}$, where $f^q$ denotes iteration and $s\in\{3,4,6\}$. The heights can be left unknown because the last 10 digits stabilize after 11 iterations.

This result has a separate paper proof and has not been formalized in Lean.

[Proof, small inputs and last 100 digits](digits/README.md) · [Python calculator](digits/digits.py) · [Finite checks](digits/check.py)
