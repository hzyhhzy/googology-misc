# 用多步秩比较确定标准式

[搜索](../engine/free_network.py)　[Lean 单步](../engine/free-lean/FreeNetworkEdge.lean)　[Lean 求值定理](../engine/free-lean/FreeNetworkNorm.lean)　[含纸面证明的方法](../engine/free_chain.py)　[总览](free-bms.zh-CN.md)

设要计算 $P$。可用的比较不限步数，也不要求中间表有标准化算法。只需找到两条路径
$$
 A\preceq\cdots\preceq P\preceq\cdots\preceq C,
 \qquad
 \operatorname{NF}(\operatorname{floor}(A))
 =
 \operatorname{NF}(\operatorname{ceiling}(C)).
$$
这里 $X\preceq Y$ 表示 $N(X)\le N(Y)$。两端的 [floor、ceiling](free-envelope.zh-CN.md) 均满足标记条件。用标记版总算法计算两个标准式，一致时便得到 $P$ 的标准式。允许任一路径长度为零。

## 1. 完全交给 Lean 检查

例子可用 `python -B free_network.py 000 010 112 212 --all --lean` 复算。

| 从小到大排列 | 从上一行到本行的依据 |
|---|---|
| `000 110 110 220` | 标记下界 |
| `000 010 110 220` | [推迟第一行](free-deferred.zh-CN.md) |
| `000 010 110 212` | [周期上逐项比较](free-stream.zh-CN.md) |
| **`000 010 112 212`** | [单向行号](free-row-le.zh-CN.md) |
| `000 010 120 220` | [同时降行](free-demote.zh-CN.md) |
| `000 001 012 022` | [等秩行号](free-rows.zh-CN.md)反向 |
| `000 011 020 022` | 同时降行 |
| `000 110 200 220` | 等秩行号 |

首尾两表都满足标记条件，标准式都是 `000 110 220`。程序没有读入这个结果。

[有限判据](../engine/free-lean/FreeNetworkEdge.lean)还包含[父链比较](free-guard.zh-CN.md)、整段返回、末控制平移的两个方向、实际展开项到原表、标记端点等。每个比较步骤给出目标和理由，必要时附带见证。`walk` 分别从 $P$ 逆向、正向检查，不接受只给列名而缺少所需见证的步骤。`solve` 自行求两端的标准式。定理 `BM.Table.Free.Network.solve_correct` 证明一旦有输出，它标准、与输入同秩且在同高标准表中唯一，并给出关于左端宽度与高度的长度上界。定理只用 `propext`、`Classical.choice` 和 `Quot.sound`。路径的选取、Python 写入的文件和外部枚举算法都不属于该定理的前提。

## 2. 有限搜索

程序将所考察的表作为顶点，找到一次 $X\preceq Y$ 就加入有向边 $X\to Y$。等秩可以往返。给每个顶点的初始下界用其标记下界的标准式，初始上界同理。结果全是同高标准表，可用字典序比较。

对下界按值从大到小处理，相同值的起点一起入队。沿正向边广度优先搜索，访问过的点不再赋值。首次访问得到所有可达下界中的最大者，等值时路径最短。原因是更强的起点已经访问了其所有后继。上界按值从小到大取反向边。除排序和单步求值外，两次传播各只需线性时间。这个结论只针对已经找到的边，漏掉的比较会影响覆盖范围。

`--all` 枚举同形状的所有表。平时可用 `--depth` 和 `--limit` 从输入附近开始找，`--turns` 允许扩宽。未夹住时给出当前两个界与 `UNKNOWN`。即使穷举了同形状的表，也可能要引入别的宽度或新的定理。

```text
python -B free-lean/build.py NetworkEdge NetworkNorm NetworkProbe
python -B free_network.py 000 111 020 211 --lean
python -B check_free_network.py 3 3 --lean --write free-network-3x3.jsonl
python -B check_free_network.py 3 4 --lean --write free-network-3x4.jsonl
```

| 形状 | 全部 | 满足标记条件 | 直接夹逼 | 多步，未加入周期 | 多步，已加入周期 |
|---|---:|---:|---:|---:|---:|
| 三行三列 | 216 | 36 | 40 | 99 | 122 |
| 三行四列 | 13,824 | 578 | 847 | 2,562 | 3,157 |

表中后两列均已逐份经 Lean 核验。加入周期后，三行四列图有 207,195 条有向边，所需最长路径合计 7 步。测试另查删掉一份关键见证及仅给两条空路径时的拒绝行为。文件[三行三列](../engine/free-network-3x3.jsonl)和[三行四列](../engine/free-network-3x4.jsonl)只记有非空路径者。每行依次为输入、由近到远的下界步骤、由近到远的上界步骤，后两项中的每一步存表与理由。`Evidence.decode` 读入，`input` 重建有限证书，`verified` 调用 Lean。两侧都空的直接夹逼无需存储。

## 3. 允许纸面证明时

[扩展程序](../engine/free_chain.py)还用到[补第一行](free-fill.zh-CN.md)等有纸面证明的等秩规则。端点可以由[局部求解器](../engine/free_solver.py)独立求出。仍然要求下界和上界相等。`--depth` 限制在线搜索的步数，`--all` 取同形状全体，`--saved` 只演算保存的路径。这一节的结果须与第 1 节的 Lean 求值区分。

```text
python -B check_free_chain.py --build --workers 4
python -B check_free_chain.py
python -B free_chain.py 000 000 011 123 --saved
python -B free_solver.py 000 000 011 123 --trace
```

对三行四列，先用预算 3、额外列数 0 独立得到 10,057 张。在未解者中用预算 1、额外列数 2 得到 9 张。以上述结果和标记端点为起点，232,783 条边又给出 502 张，合计 **10,568 张、455 种标准式**。例如
$$
{\tt 000\ 000\ 011\ 023}
 \preceq {\tt 000\ 000\ 011\ 123}
 \preceq {\tt 000\ 000\ 121\ 300}
$$
左边仅增添正格，右边比较周期。两端都归一到 `000 110 210 300`。

[511 条记录](../engine/free-3x4-paths.jsonl)都不含标准式。除上述路径格式以外，每端另有求解参数对 `[预算,额外列数]`，`null` 表示使用标记界。重放时重新生成并检查每条边，按给定参数从头求出两个端点再比对。显式指定额外列数时不调用保存的路径，因此不会循环论证。所有 511 条均已在生成时复算。
