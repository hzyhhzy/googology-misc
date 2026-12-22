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
