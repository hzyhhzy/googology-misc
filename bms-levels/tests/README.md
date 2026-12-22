# Comparing the offline converter with Lean · [中文版](README.zh-CN.md)

Run `python verify.py` in `lean/` and keep the build output. With Node.js installed, run the following command in `bms-levels/`.

```sh
python tests/compare.py
```

The script extracts the algorithm from `index.html` and runs its parser, validation, normalization, and column queries in Node.js. On the Lean side, [CheckOrdinaryHtml.lean](CheckOrdinaryHtml.lean) runs [BM.Table.columns](../lean/BMVerified.lean). Each comparison checks rejection or the complete output matrix. Use trusted page sources only.

The 139 comparisons cover levels, parent addresses, trailing zero padding, skipped levels, invalid parents, and small examples of both compressed formulas. They compare the page’s automatic and general modes with Lean’s `.auto`. Lean’s `.fast 0` forces a fallback for inputs that need rewrites, allowing a separate comparison with sparse separation on the page.

These tests cover selected inputs and outputs. Browser events and resource limits remain outside their scope. A proof of equivalence on all inputs would require a separate argument.
