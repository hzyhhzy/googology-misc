# 任意父地址 BMS 的标准化

研究稿。输入是一串等高列，每列从低行到高行排列，第 $i$ 列的每格可独立取 $0,\ldots,i-1$。0 表示没有父项，例如 `000 100 102` 的第三列合法。输出为同高度、同展开树秩、从某张同高对角表经有限次实际展开可达的唯一标准表。这里显示的是**父地址**。

## 已知结论与范围

* **任意表都良基，都有唯一标准式。** Lean 中的 [standard_existence](../../bms-levels/lean/BMCover.lean) 对任意有限父地址表成立；结合 [BMVerified](../../bms-levels/lean/BMVerified.lean) 所用的实际秩即可。这个存在性证明没有给出寻找标准式的总算法。
* 若每个高行父项都是紧邻低行的严格祖先，则已有[总算法、Lean 证明和网页](../../bms-parents)。这里不再假设这个条件。
* 任意版有[局部求解器](../engine/free_solver.py)，找到规则时返回标准式和推导中用到的规则名，`UNKNOWN` 表示还没有得到答案。规则名是查阅证明的线索。[局部行号证书](../engine/free-lean/FreeVerified.lean)、[直接边比较](../engine/free-lean/FreeThin.lean)、[同时降行的秩上界](free-demote.zh-CN.md)和[任意行父链比较及等秩夹逼](free-guard.zh-CN.md)有 Lean 证明；其余新增算法目前主要是纸面证明与程序核对。**任意高度、任意宽度的总算法仍是开放任务。**

在两行表中可以让低边反复回到[整段的起点](free-port-word.zh-CN.md)，并在其中穿插回到上层的双行控制。例如 `00 11 12 33 20 30` 得 `00 11 22 21 44 40`，而 `00 11 12 33 22 30` 得 `00 11 22 30`。还可[分开计数首列和其它颜色](free-port-marks.zh-CN.md)，并允许[末列在高行回到根、低行回到中间单位](free-port-cross.zh-CN.md)。例如 `00 11 12 33 20 32` 得 `00 11 22 21 44 41 66`。当所有目标沿高父回到同一根时，[只计末标记的公式](free-end-marks.zh-CN.md)可以简化其它颜色的计算。配合[连续打开两次](free-anchored.zh-CN.md)能处理任意多个高父为该根的局部段。[高父有序树的递归法](free-projective.zh-CN.md)允许树高任意，低边可以越过高父指向栈中任一祖先，也可分别计算每一组低零格来源。例如 `00 11 22 33 14 23` 得到 `00 11 22 33 30`。还可让[另一棵子树在中间插入，并多次向早先的根发送低指令](free-projective-forest.zh-CN.md)。若高边只在最后一步回到首列，也可用[两次打开后的上下界](free-projective-terminal.zh-CN.md)。对进入一个区间的全部边只引用首列、且满足行号条件的情形，任意高度均可[在原区间之后复制一份](free-duplicate.zh-CN.md)。

对任意行表，**若比较的两端至少有一端满足标记条件，逐行父链嵌入就能保证秩不等式**。由此得到[最大标记下界与最小标记上界](free-envelope.zh-CN.md)。[Lean 直接计算两端并求共同标准式](../engine/free-lean/FreeEnvelope.lean)，还证明了这种夹逼能解出的准确范围。运行 `python -B free_envelope.py 0000 0110 1221 --lean` 可得 `0000 1111`。

还可让各列使用不同的[单向行号对应](free-row-le.zh-CN.md)，或只在[前缀和一道接缝](free-stream.zh-CN.md)上验证就同时比较所有展开项。把这些定理接成[多步比较](free-network.zh-CN.md)，Lean 可以独立检查证书再给出标准式。三行三列 122 张、三行四列 3,157 张已经逐一通过。运行 `python -B free_network.py 000 010 112 212 --all --lean` 会显示一条七步推导。

还有一种任意高度的下界允许[把第一行的要求推迟到以后的高切](free-deferred.zh-CN.md)。它可以证明缺失低父的 `00 10 01 33 22 44` 与 `00 11 22 33` 等秩。运行 `python -B free_deferred.py 00 10 01 33 22 44 --lean` 会由 [Lean 检查比较条件并计算标准式](../engine/free-lean/FreeDeferredNorm.lean)。

在任意高度还可[用一列代表另一表的一整段](free-packet-return.zh-CN.md#4-允许每段选择不同的行)。每段可以选不同的行。程序 `python -B free_return.py "000 111 000 333 220 555" "000 111 100 221" --lean` 自动寻找对应，调用 [Lean 检查秩不等式](../engine/free-lean/FreeReturnCheck.lean)。与延迟比较合用后，`python -B free_return_norm.py 00 01 10 23 22 --lean` 会[核验两次比较并求标准式](free-packet-return.zh-CN.md#5-从比较得到带证书的标准式) `00 11 22`。

在任意行比较中，只保存[两个位置的投影](free-guard.zh-CN.md#7-只保留两格能精确算出同一个-k)就能精确复原整列判据。`python -B free_guard.py 000 010 121 --bounds --lean` 可显示两个标记端点，再由 Lean 检查下界、上界并求值。任意高度还可把选定的最高行控制一起降到次高行，求出[满足安全条件的最小上界](free-demote.zh-CN.md)，逐例用 [Lean 检查](../engine/free-lean/FreeDemoteCert.lean)。两行中可以把它用于[末列才高切到首列的情形](free-terminal.zh-CN.md)。

在一个周期中，若末控制在较低行也指向切点，而中间一段没有引用切点，则在相应条件下可以[只复制每份的第一列](free-period-tail.zh-CN.md)。此外，任意行都有[相邻两列合并的下界](free-contract.zh-CN.md)。两行有两个高目标时，若末控制又切向第三处，可尝试[先将高边分入区间，再取整串的极限](free-flat-limit.zh-CN.md)。例如 `00 01 21 12 42 33` 和 `00 01 20 12 42 33` 分别得到 `00 11 22` 和 `00 11 21 31 40 55`。

三行三列尚余 `000 011 222` 和 `000 111 022`。对第一张表，[Lean 证明](free-fork.zh-CN.md)给出了 `000 111` 的秩下界，并证明其第 $k$ 项的全部展开后代中，前两行能共同嵌入的最长对角表恰为 $k+1$ 列。还证明了[三个父地址在同一条中行链上](free-fork.zh-CN.md#5-三个父地址落在同一条中行链上)以及低父区间的限制。反向的秩上界仍需另证。

对第二张表，[共用第三行父项的逐段比较](free-jchain.zh-CN.md)给出下界 `000 111 110 333 300 500`。它的第 1 项 `000 111 021` 已由[逐层展开的上下界](free-jlayers.zh-CN.md)求出标准式 `000 111 110 333 300 300`，并得到这一项全部子项的公式。其第 1 子项 `000 111 020 333` 的标准式是 `000 111 110 333 300 110 666 110 888`。推导过程可参看[整段下界](free-jpacket.zh-CN.md)和[单层森林](free-jstack.zh-CN.md)。运行 `python -B free_solver.py 000 111 021 --trace` 可复算。

三行中，若一段断开外边后只发出 $(0,b,b)$，现在可以用整段的秩作为[重复次数](free-jword.zh-CN.md)，也可在第一列作根时处理一次额外的中行控制。例如 `000 111 011 300 444` 得 `000 111 110 333 300 110 600 777`，`000 111 011 310` 得 `000 111 110 333 300 110 600 777 100`。

**对任意高度，已经能算出每个分界后到底还会出现哪些低格来源。** 见[前缀切口定理](free-frontier.zh-CN.md)。还证明了[任意高度的有限过渡与共尾定理](free-eventual.zh-CN.md)。若末列最高正行是 $m$，展开至多 $\max(0,m-2)$ 份后，剩下的增量在每一种颜色上都是零或无限加法主项。该统一上界可达到，三行例子是 `000 010 020 302`。在没有外边且跨份依赖消失的一支，能用两个有限展开项的标准式直接求出极限。已对 439,781 张表逐项核对复制证书。

**任意两行、任意宽度的分界与选色，已能精确计算严格小于 $\zeta_\omega$ 的结果。** 见[有限下标的 $\zeta$ 数与复制](free-next-zeta.zh-CN.md)及[程序](../engine/free_next_zeta.py)。分界表是 `00 11 21 20`。六列中有 295,299 张低于此界，另 223,101 张至少达到此界。此次多出的 9,085 张均与早前的多种解法一致。

**第一个 $\varepsilon$ 下标不动点 $\zeta_0$ 及以下。** 见[界内的求值](free-zeta.zh-CN.md)、[等号判据](free-at-zeta.zh-CN.md)及[计算程序](../engine/free_at_zeta.py)。其标准表是 `00 11 21`。运行 `python -B free_solver.py 00 10 22 01 44 31 --trace` 得到这个等号。全部六列表中有 267,375 张严格小于，18,839 张恰好等于，232,186 张严格大于。这两步合计统一处理了 31,233 张，其中原先没有答案的 22 张也已独立核对。

**严格低于 $\varepsilon_{\varepsilon_0}$ 的旧版**见[每次重放的下标增量](free-charges.zh-CN.md)与[程序](../engine/free_charges.py)。这个界的标准表是 `00 11 20 33`。两行六列中有 254,981 张低于这个界。运行 `python -B free_charges.py 00 10 11 20 10 52 40 70` 得到 `00 11 20 30 40 50`。

**前一个范围的上限在 $\varepsilon_{\omega^{\omega^\omega}}$ 以下。** 见[同时计算低切与高切的重放次数](free-call-counts.zh-CN.md)与[程序](../engine/free_call_counts.py)。其界的标准表为 `00 11 20 30 40`。两行六列 518,400 张中有 245,913 张低于这个界。运行 `python -B free_call_counts.py 00 11 20 30 20 12 60 50` 得到 `00 11 20 30 30`，把 `12` 换成 `02` 则得到 `00 11 20 30 20 50`。

较小范围还有[两次寻找最早切口](free-second-cut.zh-CN.md)、[重复前缀与下标判据](free-double.zh-CN.md)、[多项式下标](free-polynomial.zh-CN.md)、[较低门槛的独立计算](free-blocks.zh-CN.md)、[归纳证明](free-blocks-order.zh-CN.md)、[全部有限下标](free-finite.zh-CN.md)、[第一个极限下标的等号](free-at-omega.zh-CN.md)、[小表的公式](free-below.zh-CN.md)、[统一估计](free-below-bound.zh-CN.md)和[任意分界的小投影](free-slice.zh-CN.md)。

**任意两行表还有只依赖生效槽号的 [ε₀ 三分判据](free-equal.zh-CN.md)**，见[判定算法与终止证明](free-decide.zh-CN.md)、[哪些低格在复制后会生效](free-slots.zh-CN.md)和[可独立检查的回路见证](free-circuit.zh-CN.md)。例如运行 `python -B free_decide.py 00 01 00 32 20 10 30 --witness`。此例的第 1 项仍低于 ε₀，第 2 项已经超过。两行六列 518,400 张中，79,614 张严格低于门槛，28,488 张恰好等于门槛，410,298 张严格高于门槛，分别可由回路证书和已有标准式独立核对。


**对任意两行表，有[首色的 ε 数比较定理](free-threshold.zh-CN.md)。** 任选分界，把高父为 1 的位置都换入同一个具体单色包，比较一次相对颜色投影，便确定首色是否跨过下一个 $\varepsilon$ 数。没有跨过时还给出首色的精确值。投影本身仍有尚未求解的情形，不能把这个化归当作总算法。

首色增加的任意两行末步还有[相对总秩的上下界](free-squeeze.zh-CN.md)。读出首色后可同时控制总长、单色包末尾另加的标记数。代入长度到达临界点时总长可能跳高，[严格控制临界点以下的全部权](free-small.zh-CN.md)能比直接用端点处理更多例子。比如 `00 10 00 31 33 22` 的标准表为 `00 11 10 33 30 55`。

### 怎么复算

在 [engine](../engine) 目录执行，`--trace` 打印所用的规则。`--budget` 限制可选变换的次数，默认 3。若没有指定 `--margin` 且预算至少 3，两行至多六列的输入在首次失败时会放宽中间表宽度，额外允许 4 列。两行六列有 9 张用到此重试。三行四列在相同条件下可用[比较路径](free-network.zh-CN.md#3-允许纸面证明时)重新推导 511 个结果。`--margin 0` 可显式关闭这些重试。程序只使用完整规则推导结果，不用有限个展开项猜极限。

```text
python -B free_solver.py "00 01 21" --trace
python -B free_solver.py "(0,0,0)(1,0,1)(1,0,2)" --trace
python -B free_bms.py "00 01 21" --expand 2
python -B free_cases.py 2 5 --all --out free-2x5.json
python -B check_free_solver.py 2 5 --budget 3 --deep 0 --all
python -B check_free_census6.py --find 00 11 21 02 33 05
python -B check_free_census6.py
python -B check_free_census6.py --build --workers 4
```

[完整的两行五列索引](../engine/free-2x5.json)以紧凑父地址为键，值为 `[标准式, 规则序列]`。可以直接搜索输入。`free_cases.py` 同时检查解析往返、标准性、已标准表的不动性，并与标记版复核所有满足其输入条件的表。`check_free_solver.py` 另查可复算的实际项是否严格递增且低于原表，以及等秩变换前后的标准式是否相同。

| 行 × 列 | 有答案 / 全部 | 其中符合标记条件 | 不同答案数 |
|---|---:|---:|---:|
| 2 × 4 | 576 / 576 | 151 | 82 |
| 2 × 5 | 14,400 / 14,400 | 1,901 | 521 |
| 2 × 6 | 518,400 / 518,400 | 31,851 | 3,907 |
| 3 × 3 | 214 / 216 | 36 | 40 |
| 3 × 4 | 10,568 / 13,824 | 578 | 455 |

这些计数以 `free_bms.tables` 枚举全部 $(n!)^h$ 张表。两行五列的回归还核对了 42,028 次实际展开项。三行三列核对了 616 个实际展开项。三行四列以独立求解的 10,057 张为起点，放宽中间表宽度多算出 9 张，其余 502 张经多步比较得到。运行 `python -B check_free_solver.py 3 4 --budget 3 --deep 1` 可复核。

**两行六列已经全部算通。** [压缩索引](../engine/free-2x6.tsv.gz)解压后每行依次为输入、标准式、求解路径，以制表符分隔。最长输出有 60 列。重跑默认求解器，每张都得到标准式。另查了全部 518,400 个第 0 项、所有标记输入、640 张难例的旧记录，以及 3,680,640 种删除单条正父边的操作。没有一例秩上升，其中 2,403,012 次严格下降。这个有限范围的核对无法代替一般证明。

另用 `python -B check_free_expansion6.py --workers 4 --copies` 做交叉核对。次级搜索的预算为 0，宽度上限为 15。核对了全部第 0 项、496,766 个第 1 项和 493,745 个第 2 项，均严格小于原秩，能同时求出的不同指标项按指标严格递增。另有 17,489 个展开项未能用这个预算复算。4,942,959 次等秩变换比较、696,420 次低父缩短、829,440 次高父缩短、242,208 次相邻合并及 331,242 个夹逼端点的比较全部通过。还有 30,962 个等秩变换后的表在这个预算下没有答案，这些都不计入通过数。

下表列出达到两行六列全覆盖的过程。

| 加入的规则或搜索变化 | 新解出 | 剩余 |
|---|---:|---:|
| 首次完整遍历 | 514,967 | 3,433 |
| 预算 3 的八批复查，依次增加 469、1,342、381、167、214、32、86 和 62 张 | 2,753 | 680 |
| 有限下标 11，极限下标等号 4，重复前缀 3，$\zeta_0$ 以下 6 及等号 16 | 40 | 640 |
| 末列高切和同时降行等 74，区间复制 1 | 75 | 565 |
| 低边重放整段 48，插入双行控制 27，分别计色 18，末列交叉 16，连续打开两次 39 | 148 | 417 |
| 高父有序树直接计算及在第一次打开后计算 127，配合旧规则 34 | 161 | 256 |
| 无入边的高控制提前返回 15，末列高切的上下界 27 | 42 | 214 |
| 独立分支 22，传给兄弟 10，两者与已有比较结合 2 | 34 | 180 |
| [最高行的父链比较](free-bounds.zh-CN.md#5-最高行的父链)及其它规则 | 31 | 149 |
| 允许中间式多 4 列 | 39 | 110 |
| [任意行区间替换](free-upper-box.zh-CN.md) | 4 | 106 |
| [用较晚的双行控制给首色作下界](free-transfer.zh-CN.md)及其组合 | 14 | 92 |
| [第二个高目标在独立区间内](free-flat-limit.zh-CN.md)，两种极限分别增加 16 和 8 张 | 24 | 68 |
| [省去重复的新尾段](free-period-tail.zh-CN.md) | 1 | 67 |
| [跨过整段局部扇形的高切](free-port-limit.zh-CN.md)，直接增加 11 张，与其它方法合用增加 5 张 | 16 | 51 |
| [重复前缀上的局部高触发](free-period-root.zh-CN.md) | 11 | 40 |
| [普通低段提供起始权](free-port-primed.zh-CN.md) | 4 | 36 |
| [把末次高切移到更短的表](free-terminal-cut.zh-CN.md) | 6 | 30 |
| [末次高切进入局部扇形](free-fan-cut.zh-CN.md) | 9 | 21 |
| [高切时补足推迟的低边](free-deferred.zh-CN.md) | 4 | 17 |
| [重复段保持稳定](free-stable-period.zh-CN.md) | 6 | 11 |
| 先展开重复段，再用[区间复制](free-duplicate.zh-CN.md)和[首色比较](free-transfer.zh-CN.md) | 2 | 9 |
| [把整段放到前面，用一个高格回指](free-packet-return.zh-CN.md) | 6 | 3 |
| [用两次返回补足一个额外低格](free-double-return.zh-CN.md) | 2 | 1 |
| [末列高切复制另一个高格时的总秩](free-passive-series.zh-CN.md) | 1 | 0 |

针对先前的 [640 张难例](../engine/free-2x6-frontier.tsv)，[回归记录](../engine/free-2x6-answers.tsv)保存了已求出的 640 个输入、标准式和各自的搜索预算及额外列数。用 `python -B check_free_answers6.py` 可核对这 640 个答案与原下界、标准性以及 1,599 个可独立计算的实际项。加 `--open` 列出剩余输入。若要拿指定预算重试这些输入，可用 `--search 3 4`，该选项只打印新增结果。

[640 张难例的下界表](../engine/free-2x6-frontier.tsv)逐行列出当时的输入、一个更小或等秩的输入及后者的标准式，列间以制表符分隔。用 [check_free_frontier6.py](../engine/check_free_frontier6.py) 复查。416 张用真前缀，220 张删去一条边，4 张用[安全改父](free-bounds.zh-CN.md)。全部至少达到 `00 11 21 30`，其中 583 张至少达到 `00 11 22`。这是固定的历史样本，脚本加 `--solve 0` 可查现有的直接解法。

**两行且高父只在 0、1、2 中选择时，已得到[任意宽度、任意低父的总算法](free-dual.zh-CN.md)**。独立程序 [free_dual.py](../engine/free_dual.py) 同时给出总秩和首色次数。[首色次数的算法](../engine/free_pair.py)可独立调用。原理分[固定高触发](free-stable.zh-CN.md)、[大增长以后](free-late.zh-CN.md)、[临界修正](free-critical.zh-CN.md)三种。后一篇使用[复制后重新生效的判断](free-events.zh-CN.md)。若所有非首列低父为正，首色等于总秩。低父有空格时，使用[独立分段](free-separate.zh-CN.md)、[被动尾段](free-absorb.zh-CN.md)、[相对总长](free-flow-length.zh-CN.md)和[相邻标记的间隙界](free-gap-bound.zh-CN.md)。可运行 `python -B free_dual.py "00 01 22 10 40 20" --state`，`X` 是首色，`N` 是总秩。

现在可以把第二个高父地址从 2 改为[任意一个固定位置](free-low-prefix.zh-CN.md)，所有低父仍然自由。例如 `python -B free_low_prefix.py 00 10 00 33 41 21`。结合单列区间变换，只要除 1 以外同时有低、高两行入边的位置至多一个，就能求出总秩和首色。核对了 98,496 张宽至 6 的表和 16,000 张随机长表。

[多个这样的段也能连续计算和选色](free-low-layers.zh-CN.md)。每段可以在内部任选一个高目标，允许低边越过这个目标回到该段的前部。若整表最小的正高父大于 1，可以先算从该处开始的各个低色投影，再将更早的低地址逐个接回。结合区间变换，**同时有低、高两行入边的地址总数至多两个时可以求总秩**，这两个位置可任意选取。

在原来高父至多 2 的范围，宽 2 至 6 的 123,592 张适用表已全部求值，另核对了 4,000 张特制长表。还有一个推广，可以[连续追加任意多个段](free-band.zh-CN.md)。每一段中的高父都可以指向首列或该段开头，低父可以指向首列或该段内部，两种父也都可以空。这样允许全表使用任意多个不同的高目标。所有这些表还可以[单独求任意一组低行零格在展开词中的出现次数](free-band-colours.zh-CN.md)，例如 `python -B free_band_colours.py 00 01 22 00 12`。

**在任意非空前缀后面以 `11` 或 `01` 为根，再接一个平层，也已得到[整类的算法](free-root-band.zh-CN.md)。** 设新根的地址为 $s$。随后每个正低父都不早于 $s$，高父取 $0,s,s+1$。先求[升层后的首色](free-elevate.zh-CN.md)，其中[双层标记](free-stratum.zh-CN.md)、[大增长后的继续计算](free-elevate-late.zh-CN.md)与[临界处重新触发的修正](free-elevate-critical.zh-CN.md)处理使用变量的内部高格。总秩另用[放大一个标记再左除](free-marker.zh-CN.md)、[共尾三投影](free-root-flows.zh-CN.md)及[停止增长后的三个私有位](free-root-band.zh-CN.md#2-最后增长以后的两类副本)。例如 `python -B free_root_band.py 00 11 22 03 33 03`。若根后的低边均不指向该根，还可[由末尾单独一条低边重复整段](free-repeat-root.zh-CN.md)。

另有一类可完整计算。任意非空前缀后在位置 $s$ 接 `11`，此后低父都不小于 $s$，高父可任意取 $0,1,s,b$，其中 $b>s$ 是任选的一个位置。见[同时使用三种高父的计算](free-twin.zh-CN.md)。两个内部高目标之间的低地址可以任意多。例 `00 11 20 21 33 42` 得 `00 11 22 32`，而 `00 11 20 31 33 22` 得 `00 11 22 22`。

仍取三个正高目标 $1,s,b$ 时，段首也可以是 `10`，此后的低边可以为空或指向段内任意较早位置。已得到[擦边、固定触发的精确式和总秩判据](free-indirect.zh-CN.md)，例如 `00 10 01 03 22 33` 的标准式为 `00 11 22 31 44`。擦边判据只保持首色，总秩另证。

根段中再允许低边和高边直接指回全表首列时，可用[第一次低返回以后的下标下界](free-after-mark.zh-CN.md)和上界比较。例 `00 01 10 33 22 40` 的首色和总秩都等于 `00 11 22 30 44 50`。即使[根段开头没有高父](free-delayed-root.zh-CN.md)，后面仍可能凑够每个副本必须给出的低指令数，例如 `00 00 12 21 33 42` 得 `00 11 22 33 42`。现在还可以[保留中间所有低地址，分别计算两种高父的贡献](free-root-bound.zh-CN.md)，例如 `00 00 12 21 33 21` 得 `00 11 22 33 21`。

上述算法中的一个子类可单独处理。若前两列为 `00 10` 或 `00 11`，其余列的低父均不等于 1，高父均不超过 2，可用[专门算法](../engine/free_single_length.py)直接计算。条件内允许低父为空。该子类宽 2 到 6 的 20,858 张表已逐张核对。举例，`00 10 02 31 20` 的首色为 $\omega^\omega$，总秩的标准表是 `00 10 20 30 40`。

另一类可以从任意前缀 $A$ 开始，接一列 $G=(1,1)$，再接只在 $G$ 及以后的部分内部引用的 $T$。把 $G$ 还原为空列后，先研究这张内表，再计算以 $A$ 为前缀时的作用。见[新高父上的换底定理](free-elevate.zh-CN.md)、[两层标记与内部大增长](free-stratum.zh-CN.md)、[大增长后的任意后文](free-elevate-late.zh-CN.md)、[临界时保留条件记录](free-elevate-critical.zh-CN.md)。若内表高父都不超过 2，首色次数已可计算。求总秩还需附加条件。

## 卡在哪里

`00 10` 和 `00 01` 都表示 $\omega$。接上同一个 `21` 时，第一张的标准式是 `00 11`，秩为 $\varepsilon_0$；第二张的标准式是 `00 10 20 10`，秩为 $\omega^{\omega+1}$。因此不能把每个前缀先换成标准式再接下一列。

末控制的最高正行选择切点 $u$。新块中的内部边随该份移动，外部边不动。接缝低于控制行的各格取自末列，内部目标指向**前一份**；其余各格从 $u$ 继承。某个低父原来能沿链回到首列，复制后可能改接或消失。需要知道哪些位置仍会触发重放，还要知道来自这些位置的次数及排列。在三行以上，同一个接缝还会保留多种不同高度的指令。[展开实现](../engine/free_bms.py)与[高低行的切口例子](free-box.zh-CN.md)写明了实际规则。

## 研究路线

1. **任意高度的组合论。** [单边列](free-unary.zh-CN.md)及[单峰](free-peak.zh-CN.md)，[消去区间及直接嵌入](free-box.zh-CN.md)，[任意行区间替换及上界](free-upper-box.zh-CN.md)，[有入边区间的复制和折叠](free-duplicate.zh-CN.md)，[重排行号](free-rows.zh-CN.md)，[拆分与压缩](free-frag.zh-CN.md)，[分开同一行的不同边](free-overlap.zh-CN.md)、[沿中行保留下组目标](free-endpoint.zh-CN.md)、[分组上界](free-proxy.zh-CN.md)，[上、下界和安全改父](free-bounds.zh-CN.md)，[局部多寄存器](free-scan.zh-CN.md)及[双指向](free-local.zh-CN.md)。
2. **按低格来源计数。** [首列公式](free-root.zh-CN.md)引入首色次数 $X$ 和总长 $N$，它们在上面两张同秩的前缀中恰好分别是 $(\omega,\omega)$ 与 $(1,\omega)$。[低边接回](free-splice.zh-CN.md)、[整份重放](free-positive.zh-CN.md)、[闭段](free-packet.zh-CN.md)和[首色触发条件](free-activity.zh-CN.md)说明何时可以只追踪这些量。[两行任意表的颜色增量](free-cofinal.zh-CN.md)证明每次有效控制的任一正颜色增量都是无限加法主项，可用[各色投影](free-projection.zh-CN.md)合并计算，或用[前缀接收的几种指令](free-signal.zh-CN.md)计算总秩。
3. **两行。** [所有高父只到首列的首色](free-fan.zh-CN.md)及[总长](free-fan-length.zh-CN.md)解决这一类的任意宽度，并已推广到[任意单色权](free-weighted.zh-CN.md)和[可从开头引用的混合段](free-flexible.zh-CN.md)。[区间条件](free-visible.zh-CN.md)与[从右剥离](free-peel.zh-CN.md)给出另一种可计算的推广。[打开](free-open.zh-CN.md)、[分层换底](free-open-balanced.zh-CN.md)、[两色投影](free-colour.zh-CN.md)、[延迟接收](free-delayed.zh-CN.md)、[第一次高触发前已有大权](free-primed.zh-CN.md)、[局部高触发不使用外来权](free-stable.zh-CN.md)、[一般的末段比较](free-response.zh-CN.md)、[最后一次大增长以后的任意列](free-late.zh-CN.md)、[多条低边回到首列后的大增长](free-major.zh-CN.md)、一条低边离开后段的[首色](free-single.zh-CN.md)、[总长](free-single-length.zh-CN.md)与[灰色间隙](free-single-small.zh-CN.md)和[外层极限](free-outer-lift.zh-CN.md)处理多种高父交叉。另有[正低父根段](free-port.zh-CN.md)、[整段扫描](free-pulses.zh-CN.md)、[重放递推](free-replay.zh-CN.md)及[反复回到同一段首](free-levels.zh-CN.md)。
4. **更高行中的极限。** [周期链](free-rise.zh-CN.md)、[短周期](free-ladder.zh-CN.md)、[外部动作](free-exterior.zh-CN.md)、[密集第三行控制](free-triple.zh-CN.md)、[由另一张表控制双指令的序数次重复](free-jword.zh-CN.md)、[交替链的极限](free-alternating.zh-CN.md)、[中间行子树条件](free-cone.zh-CN.md)、[提高第一格](free-third.zh-CN.md)、[配对的第三行控制](free-shield.zh-CN.md)、[$\varepsilon$ 后继的超限迭代](free-epsilon.zh-CN.md)与[第一个不动点](free-fixed.zh-CN.md)。

各文中的序数运算使用[标准表算术](standard-arithmetic.zh-CN.md)；较深的两行运算使用[两行记号树](../bms-two-row/tower-order.zh-CN.md)。
