# 原版标记层级 BM4 换算器的 Lean 4 证明 · [English](README.md)

本目录给出可执行的通用换算算法及其正确性证明。高度和宽度均为任意有限自然数。用户输入须至少有一行一列，内部表允许零列。数值模式按上一行的父链查找本行第一个更小值，正数必须恰比父项大 1。父地址模式只接受能由上述数值规则还原的表。

**主定理是 [BMVerified.lean](BMVerified.lean) 的 `BM.Table.normalize_correct` 和 `BM.Table.columns_iff`。** 标准表指能从同高度的某张对角表真实下降到达的表。等秩指基本列展开关系的良基秩相等。结论没有把序数记法系统的强度猜想、任意指定父项输入的标准化，或某个现成标准化算法的正确性列为前提。

## 一键复核

固定版本为 Lean `v4.33.1`，Mathlib 修订 `eba3d887fc52c98627f4b81507c0efc3096e91b9`。准备好 Python 3.10 以上、Git 和带 Lake 的 Lean 工具链后，在本目录运行

```sh
python verify.py --setup
```

这条命令用 Lake 获取依赖和 Mathlib 缓存，然后逐个从源码重建 175 个 BM 模块、13 个共享模块，运行 13 个换算实例，并核对 [BMAudit.lean](BMAudit.lean) 中 23 条 `#print axioms` 输出。脚本只接受 `propext`、`Classical.choice`、`Quot.sound` 或它们的子集。BM 模块把警告视为错误，共享包按原样编译，保留其已有的弃用警告。`FiniteDemandReflection.lean` 中使用旧名称 `Transitive` 会触发这类警告。

如果依赖已经可用，直接运行 `python verify.py`。它优先读取 `LEAN_PATH`，也会发现本工程的 Lake 缓存及原工作区中已安装的固定版本工具。可以用 `--lean` 指定编译器，内存有限时用 `--jobs 1`。脚本按导入顺序重新编译所有列入检查的 Lean 模块，默认写入 `.build/lean`。旧的项目编译产物不在交付包内。

习惯使用 Lake 时也可以单独执行

```sh
lake --keep-toolchain update
lake exe cache get
lake build
lake env lean BMAudit.lean
```

工作区从 `../../ordinal-notations/lean/shared/src` 引用共享证明。独立 ZIP 在 `shared/` 附上相同的 13 份源文件、对应 Lake 配置和 SHA-256 清单。`python bundle.py` 可以重新创建 `.build/bm4-levels-lean.zip`。其中不含 Lean 二进制、Mathlib 缓存或本机绝对路径。

## 运行例子

以下代码可以保存为 Lean 文件，在 Lake 构建后用 `lake env lean 文件名.lean` 执行。输入和输出均按列排列。短列末尾补零，高度取最长一列并且至少为一。

```lean
import BMVerified
open BM.Table

#eval columns [[], [1,1], [2,2,1]]
-- some [[0,0,0], [1,1,1]]

#eval columns [[], [1], [2,2]]
-- none

#eval columns [[], [1,1], [2,2,2]] .sparse .parents .numbers
-- some [[0,0,0], [1,1,1]]

#eval columns [[], [1,1], [2,2], [3,3,1], [4,3]]
-- some [[0,0,0],[1,1,1],[2,1,0],[1,1,0],[2,2,1],[3,2,0],[2,2,0],[3,3,1],[4,3,0]]
```

`columns A method fmt out` 的默认参数为 `.auto .numbers .numbers`。`fmt` 和 `out` 均可选 `.numbers` 或 `.parents`。`.reference` 做逐行分离，`.sparse` 只做有风险的分离，`.auto` 先尝试快速改写，`.fast W` 允许自行指定快速阶段的宽度限制。设为 0 可以测试重启。输出为 `none` 表示输入不合法。

## 主定理的含义

给定高度 `h`，令 `P : BM.Table h` 是任意 `Ordinary` 父表，`o` 是这个性质的证明。对每个 `method : Method`，令 `Q := P.normalize o method`。`normalize_correct` 的结论为

```lean
Q.Standard ∧ rho Q = rho P ∧ Q.Ordinary ∧
Q.n ≤ (P.prepare true).widthBound ∧ Q.n ≤ 2^(exponent h P.n) ∧
(∀ S : Table h, S.Standard → rho S = rho P → S = Q)
```

`normalize_fixed` 给出输出等于原表当且仅当输入已标准。`methods_agree` 给出所有通用路线的输出相等。`convert_iff` 和 `columns_iff` 把同一结论接到有限输入的读取和输出上。后一条说 `columns A method fmt out = some B` 当且仅当存在同高表 `P,Q`，使得 `P` 是 `A` 的合法读入，`Q.Standard`、`rho Q = rho P` 且 `B = Q.display out`。`numeric_accept` 恰好判定 `ValidNumbers`，`convert_result` 还证明合法输入得到非空结果，按任一种表示再读回得到同一张表。

## 证明链

1. [BMTable](BMTable.lean)、[BMTurn](BMTurn.lean) 和 [BMOrder](BMOrder.lean) 规定地址、接缝、复制和真实下降。列与行从 1 开始，0 地址表示无父项。`Step A B` 要求 `B` 非空且 `A = B.expand k`，`k` 遍历所有自然数。`Standard P` 定义为存在 `m` 使 `Desc (diag h m) P`，允许有限次以上真实步骤，包括零步。
2. [BMAcc](BMAcc.lean) 的 `step_wf` 对所有有限三角父表证明展开良基，所用共享结果为 `FiniteDemand.initial_representation` 和 `FiniteDemand.HostAmbient.actual`。`rho` 定义成 `IsWellFounded.rank Step`，`rho_eq` 表明它是所有直接后继秩的后继之上确界。其余组合证明使用 [BMOrder](BMOrder.lean) 的 `Rank` 接口。最终 [BMVerified](BMVerified.lean) 使用 `ordinalRank` 与 `equal_iff_rho` 消除抽象接口，最终定理没有 `[Rank h]` 参数。有限反射论证由 Lean 和 Mathlib 承担，这里没有将它内部化为某个弱子理论中的推导。
3. [BMLevels](BMLevels.lean)、[BMNumeric](BMNumeric.lean)、[BMShift](BMShift.lean) 证明最近较小查找、逐级条件、父表和数值互逆及展开时的深度平移公式。`expansion_values` 保证每个指标的父表展开与数值基本列一致。
4. [BMCompare](BMCompare.lean) 到 [BMIntrinsic](BMIntrinsic.lean) 将局部比较与真实标准性联系起来。[BMGreedy](BMGreedy.lean)、[BMLocate](BMLocate.lean)、[BMOrbit](BMOrbit.lean) 构造首个失配前缀、最后一个同宽非标准前缀、生成表及当前复制位置。
5. [BMPrepare](BMPrepare.lean) 证明两种分离预处理保持秩并满足初始条件。[BMDelete](BMDelete.lean)、[BMHeadRank](BMHeadRank.lean)、[BMShieldRank](BMShieldRank.lean) 证明删兄弟、块首提升、块内投影、带后文和临时分离的单步等秩。[BMAdvance](BMAdvance.lean) 将它们接到实际计算的改写上。
6. [BMBook](BMBook.lean) 的 `Reference.authorized`、[BMCarry](BMCarry.lean) 的 `Edit.book` 证明保护记录始终可用，包括虚拟外部列的来源证明。引用下一行的限制因此在每次参考改写时自动成立。
7. [BMLabels](BMLabels.lean) 到 [BMWidth](BMWidth.lean) 用初始首行祖先链的子集给当前列编号。编号不碰撞。设分离后初表为 `O`，共 `N` 列，记第 `i` 列首行数值为 `lᵢ`，根为 0。`Labels.bound` 和 `widthBound_le` 给出每轮宽度上界

$$
 W(O)=\sum_{i=1}^{N}2^{\max(0,l_i-1)}\ \le\ 2^{\max(0,N-1)}.
$$

   [BMPrepCount](BMPrepCount.lean) 中的 `prep_sparse` 与 `prepare_correct` 一起给出以原输入列数 `n` 表示的输出上界

$$
  2^{\min\left(\binom n2,\ (n-1)\max(1,h-1)\right)}.
$$

8. [BMCode](BMCode.lean)、[BMReady](BMReady.lean) 和 [BMLoop](BMLoop.lean) 把严格字典序上升转成有限自然数预算的下降。`Steps.reference`、`Steps.fast` 还限制了每一段运行的步数。参考循环的定义没有燃料参数和越界分支。快速尝试若越界，则从原输入重新进入稀疏参考路线。`Progress.width` 给出尝试下一张表的临时宽度至多为当前宽度的两倍加一。
9. [BMNormalize](BMNormalize.lean)、[BMInput](BMInput.lean)、[BMConvert](BMConvert.lean)、[BMVerified](BMVerified.lean) 组装完整换算器。[BMExamples](BMExamples.lean) 中的可执行回归检查与数学证明各自独立。

## 对应网页实现的范围

| `ordinary-bms.html` 内部操作 | 本目录已证明的数学操作 |
| --- | --- |
| `natural`、`depths`、`convert` | `decode`、`depth`、`readInput`，包括数值跳级拒绝和父表回读检查 |
| `locate`、`merge`、`unfold` | `standardB`、`failure`、`critical`、`generator`、`roll`，用逐步同宽下降和真实展开计算 |
| `preparation`、`separate` | `prepare sparse`、`separate`，包括稀疏和逐行两种调度 |
| `external` | `external` 取同宽链上首个符合 `Fits` 的前缀 |
| `step(p,true)` | `advance true`，含外部选择和保护记录的继承 |
| `step(p,false)` | `advance false`，含接缝和需要时插入分离列 |
| `run` 的通用循环 | `normalizeWith`。自动模式快速宽度截到 `2^min(32,e)`，其中 `e` 是上述稀疏指数。越界时重启 |
| `twoFormula`、`chain`、按列提取 | 此通用包对这些输入运行相同的通用算法，压缩公式及其随机访问程序在本包的定理范围以外 |

这里证明的是 Lean 定义的算法。网页用单次扫描合并同宽链、跳过搜索中间项并用数组缓存，Lean 的基础版逐步搜索，直接检验数学条件。网页优化与 Lean 函数逐行等价、文本解析、浏览器事件、BigInt 和 JavaScript 表示的内存限制都未纳入上述定理。停机证明指无资源上限的数学计算。实际机器的时间和空间仍可能耗尽。

## 共享基础与来源

`FiniteDemandHostAmbient` 的传递闭包包括 10 个 `FiniteDemand*.lean` 与 `OrdinalFormal/Columns.lean`、`OrdinalFormal/ReflectionTransport.lean`、`OrdinalFormal/ColumnRepresentation.lean`。准确模块名单在 [lakefile.toml](lakefile.toml) 中。`ReflectionTransport.lean` 由 [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/tree/1689b21131b488ec2ba2515bd630360371a2389d) 的根索引表示模块整理而来。保留文件原声明，Apache 2.0 文本在工作区 `ordinal-notations/lean/licenses/1Y-Apache-2.0.txt` 或 ZIP 根目录。Mathlib 及其依赖由 Lake 单独获取。
