# 离线网页与 Lean 算法的交叉测试 · [English](README.md)

在 `lean/` 中运行过 `python verify.py` 并保留其构建产物后，安装带有 Node.js 的运行环境。在 `bms-levels/` 中执行

```sh
python tests/compare.py
```

该脚本读取同一份 `index.html` 的算法部分，用 Node.js 运行网页中的解析、输入检查、换算与取列函数。另一侧通过 [CheckOrdinaryHtml.lean](CheckOrdinaryHtml.lean) 运行 [BM.Table.columns](../lean/BMVerified.lean)。逐项比较拒绝结果或完整的输出矩阵。脚本只适用于可信的网页源码。

共 139 次比较，包含数值输入、父地址输入、末尾补零、跳级和无效父地址、两种压缩公式的小例。网页的自动和通用模式与 Lean 的 `.auto` 比较。另用 Lean 的 `.fast 0` 迫使需要改写的输入切换到备用路线，再与网页的稀疏分离结果比较。

这些测试覆盖选定的输入和输出。它们不验证浏览器事件或资源上限，也不能替代对所有输入的等价性证明。
