# 标记父项标准化的 Lean 4 证明 · [English](README.md)

[`ParenVerified.lean`](ParenVerified.lean) 给出从绝对父地址到标准表的可执行接口。[`ParenNormalize.lean`](ParenNormalize.lean) 中的 `BM.Table.Parents.normalize_correct` 对每个 `P : BM.Table h` 和 `m : P.Marked` 证明，令 `Q := Parents.normalize P m`，则

- `Q.Standard`，即 `Q` 从某张同高对角表经真实展开可达。
- `rho Q = rho P`，其中 `rho` 是[展开关系的良基秩](../../bms-levels/lean/BMAcc.lean)。
- `Q.Ordinary`。输出满足原版最近父项条件，可无损转换为层级。
- `Q.n ≤ 2^(P.seed.n-1)`。正高度、正宽度输入还满足 `Q.n ≤ 2^((P.n-1)*h)`。
- 对任何同高标准表 `S`，若 `rho S = rho P`，则 `S = Q`。

`Parents.normalize_fixed` 进一步说明输入恰在已经标准时保持不变。`Parents.normalize_ordinary` 对原版输入证明结果与原版的所有求值方式一致。

## 复核

采用 Lean `v4.33.1`、Mathlib 修订 `eba3d887fc52c98627f4b81507c0efc3096e91b9` 和 Python 3.10 或以上。保留仓库中并列的 `bms-levels` 与 `bms-parents` 两个目录。工具链和 Git 安装好后，在本目录运行

```sh
python verify.py --setup
```

脚本复用[原版的 Lake 配置](../../bms-levels/lean/lakefile.toml)，从源码重建 13 个共享模块、175 个原版模块，再重建 338 个标记父项模块。已有 Mathlib 缓存时可省略 `--setup`。原版的共享依赖可能打印弃用警告，BM 与 Paren 模块都将警告视为错误。原版校验 23 份公理报告，标记父项通过 [`ParenAudit.lean`](ParenAudit.lean) 校验 29 份，只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集。另有 [15 个输入输出测试和 4 个不同尝试上限测试](ParenExamples.lean)。

原版重建产物默认写到 `../../bms-levels/lean/.build/lean`，标记父项写到本目录的 `.build/lean`。若原版已经在同一修订下验证过，可以运行 `python verify.py --reuse-levels`。用 `--levels` 和 `--output` 指定这两个编译目录，`--lean` 指定编译器。重编时，原版可用 `--jobs 1` 降低峰值内存占用。共享证明的来源与许可证见[原版说明](../../bms-levels/lean/README.zh-CN.md)。

## 调用

在本目录运行默认构建后，可直接从标准输入按行传入 JSON 格式的列数组。以下命令在 PowerShell 和常见 Unix shell 中都可用。

```sh
echo '[[],[1],[2],[3,1]]' | python run.py
```

每个有效输入输出一个二元数组，第一项是标准父地址矩阵，第二项是相应层级。非法父表返回 `null`。上例输出为 `[[[0,0],[1,1]],[[0,0],[1,1]]]`。这个命令调用 [Lean 驱动](../tests/CheckMarkedHtml.lean)，只需启动一次即可连续处理多行。

直接在 Lean 中使用时，最简接口为

```lean
import ParenVerified
open BM.Table

#eval Parents.columns [[],[1],[2],[3,1]]
-- some [[0, 0], [1, 1]]
#eval Parents.columns [[],[1],[2,2],[2,1],[2,2]] .numbers
-- some [[0, 0], [1, 1], [2, 2]]
#eval Parents.columns [[],[],[2],[3,1]]
-- none
```

`Parents.columns` 默认输出 `.parents`。列表按列排列，短列在高行补零。`Parents.read h n f` 和 `Parents.convert h n f` 处理给定高度、宽度和单元格函数的输入，实列和实行均从 1 编号。内部第 0 行是前驱链，第 0 列表示无父。外部接口拒绝零列或零行，内部表允许空表。

[`ParenRead.lean`](ParenRead.lean) 的 `Input` 逐格核对地址，避免把越界地址替换成零后误接收。`convert_accept` 刻画接受域，`convert_iff` 刻画返回的表，`convert_result` 证明非空性、列数上界和两种输出的原版回读性质，`columns_iff` 给出完整的列表接口规格。

## 证明路线

### 1. 展开关系与标准域

`Table h` 只内置地址严格向左的限制。`P.Marked` 要求正的 `p(i,r+1)` 能沿第 `r` 行从 `p(i,r)` 到达，可以越过较近候选。`P.Ordinary` 进一步要求由各行的深度按最近较小值规则还原出原表。

[`ParenRank.lean`](ParenRank.lean) 在所有向左地址上给出良基性与存在唯一性。可执行程序通过有限表运算得到答案，运行时无需求序数秩。下面的 `≈ʳ` 表示两个展开秩相等，`≺ₗ` 是按列、再按行比较的严格字典序。

### 2. 参考路线的预处理和局部改写

[`seedPass`](ParenPlantAt.lean) 自右向左处理各个旧列。对列 `a`，记 `incoming a` 为直接引用它的最高行号，无引用取 0。分离操作在该列后插入新列，并只在确定的区间内重定向地址。[`Fence.rank`](ParenSplit.lean) 证明一次分离等秩。[`Marked.seed_spec`](ParenSeedPass.lean) 给出整段预处理的等秩性和精确宽度

```text
N = n + ∑_{1 ≤ a < n} max(incoming(a) − 1, 0).
```

因此 `N ≤ n+(n−1)(h−1)`。一旦到达标准表，循环立即结束。否则 [`Focus.find`](ParenCrack.lean) 确定第一个非标准前缀的末列 `x`，前 `x−1` 列组成标准表。[`markedStep`](ParenMarkedStep.lean) 只读取当前表。

| 情形 | 可执行分支和关键证明 |
| --- | --- |
| 第一行跨过更近候选 | [`Crack.run`](ParenLop.lean) 确定可删除的区间，必要时先提高父地址。[`Crack.raisedRank`](ParenUse.lean) 比较改写前后的秩。 |
| 更高行跳过父项 | [`Skip.find`](ParenSkip.lean) 确定失配行和被越过的列。[`skipPlan`](ParenOpening.lean) 分出活动、直接返回、继承和弱前缀。 |
| 弱前缀已标准 | [`ReturnCase`](ParenReturnCase.lean) 记录末段和后文条件。[`ReturnCase.progress`](ParenReturnAt.lean) 给出合法、等秩、字典序严格上升的实际改写。 |
| 原版前缀或降低后的投影来源 | [`GateInput.source`](ParenOpening.lean) 确定生成表。[`gateStep`](ParenGateEdit.lean) 处理可删兄弟段、根合并和投影。 |

`Tended.step` 证明符合归纳条件的非标准表必然命中一条规则。`Change.progress` 汇总每条规则的合法性、等秩性和严格进展。

### 3. 宽度界为什么能保证终止

单步的字典序严格上升在列数不限时不足以保证停机。证明为每列引入两个自然数函数。`f i` 记录列所在私有区间的末端，`c i` 记录列继承的位置编号。这些是存在性见证，程序不必维护它们。

- [`Tended`](ParenTended.lean) 约束区间的首行路径、较高行的局部比较，以及[区间外高行引用与末段](ParenWatch.lean)。[`Bed`](ParenBed.lean) 将条件组织为逐区间可搬运的命题。
- [`Palette`](ParenSeats.lean) 要求编号取值在 `1…N` 内且不下降。编号 `k` 的连续段长至多 `2^max(N−k−1,0)`。同一区间可以有多个编号，越过区间末端仍重复同一编号的列必须是无后续使用者的辅助列。`Seats.bound` 通过后缀归纳给出总宽度上界。
- [`Marked.seed_state`](ParenInBounds.lean) 建立初态。[`OpenEdit.state`](ParenWeakState.lean) 和 [`GateEdit.state`](ParenPoolState.lean) 分别处理两组改写。`InBounds.next` 同时给出新状态的不变量和单步进展。

取 `W=2^(N−1)`。固定高度和最大宽度后，所有表都可用有限字母表编码。[`budget`](../../bms-levels/lean/BMCode.lean) 随字典序严格上升而严格下降。[`markedLoop`](ParenMarkedLoop.lean) 以此为终止度量。`MarkedSteps.sound` 还给出实际改写步数不超过首末剩余预算之差。列数界不蕴含单指数时间界。

### 4. 有界尝试和回退

[`tryStep`](ParenTryStep.lean) 在预处理前直接测试局部条件，[`tryLanding`](ParenTryReturn.lean) 和 [`tryGate`](ParenTryGate.lean) 只要求对应改写需要的引用约束。若高行入边挡住某步，程序可以只在相关列做一次分离。[`fuseGap_ok`](ParenMarkedTrial.lean) 允许在两次分离能逐格对合的条件下消掉临时列。恢复原版合法性后，可直接调用原版标准化。

快速路线会记住做分离前的表。遇到重复、条件不足或尝试次数用完时，回到原输入执行 `preparedRun`。`markedTrial_correct` 证明所有成功的尝试都给出标准且等秩的结果。[`withLimit_eq`](ParenNormalize.lean) 由标准代表唯一性证明任意步数上限都给出相同结果，取 0 强制参考路线，默认取 4096。快速路线的中间表不使用参考路线的宽度证明。

## 适用范围

这里检查的对象是 Lean 源程序和定理。JSON 驱动、网页解析、JavaScript 计算和界面不属于 Lean 定理的结论，另有[独立测试](../tests/README.zh-CN.md)。对于仅向左但允许高行父项脱离低行祖先链的表，已有[接缝重启引理](ParenOpen.lean)和[单个非祖先例子](ParenLoose.lean)。上面的 `Parents.columns` 不把这些表当作合法的标记表。
