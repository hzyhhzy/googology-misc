# 任意连接 BMS 标准化与三模式换算器 · [English](README.md)

**[下载单文件换算器](https://raw.githubusercontent.com/hzyhhzy/googology-misc/main/bms-free/index.html)**　·　[本地文件](index.html)　·　[研究总览](proofs/free-bms.zh-CN.md)　·　[分主题证明目录](proofs/README.md)

把 `index.html` 保存到本机，用支持 WebAssembly、Web Worker 和 DecompressionStream 的浏览器打开。首次加载需要解压内置程序。无需安装 Python、连接网络或启动服务器。GitHub 预览页显示源码，可用“Download raw file”下载。

## 三种输入

| 网页选项 | 命令行 | 每格的含义 | 求解范围 |
| --- | --- | --- | --- |
| 标记层级 | `levels` | 原版 BM4 层级，按最近较小值找父项。每格必须等于找回的父链长度 | [所有合法输入](../bms-levels/README.zh-CN.md) |
| 标记父项 | `parents` | 绝对父列号。高行的正父项须在本列紧邻低行的严格祖先链上，可以跳过近祖先 | [所有满足该条件的输入](../bms-parents/README.zh-CN.md) |
| 任意标记父项 | `free` | 每一行独立指定父项。低行无父时高行也可以有父 | 现有规则能完整推导的输入，包含只有纸面证明的情形 |

列从 1 编号，0 表示无父。每对括号写一列，从第 1 行起依次往高行写。短列末尾补零，`()` 表示全零列。`(0,0)(0,1)(2,1)` 也可简写成 `00 01 21`。简写中每位是一格，多位数请写成 `(12,3)`。选“按行”时，第 1 行写在最上面，同行各格用空格隔开，各行等长。

点“标准化”或按 Ctrl + Enter。可以在父地址和层级之间切换输出，点矩阵中的格子查看祖先链，展开“换算依据”查看规则。大表只截短矩阵预览，复制按钮保留完整标准式。

| 模式 | 输入 | 输出的父地址或提示 |
| --- | --- | --- |
| 标记层级 | `()(1,1)(2,2,1)` | `000 111` |
| 标记父项 | `()(1)(2)(3,1)` | `00 11` |
| 标记父项 | `00 01 21` | 输入有误。第 2 列第 1 行没有祖先，第 2 行不能指向 1 |
| 任意标记父项 | `00 01 21` | `00 10 20 10` |
| 任意标记父项 | `00 10 11 20 10 52 40 70` | `00 11 20 30 40 50` |
| 任意标记父项 | `000 111 021` | `000 111 110 333 300 300` |
| 任意标记父项 | `000 111 022` | 尚未解决 |

### 什么情况下给答案

[统一入口](engine/converter.py)先按所选模式验证输入。第三种模式遇到满足祖先条件的表时使用标记父项算法，其余交给[任意连接求解器](engine/free_solver.py)。求解器可以使用直接公式、保持秩的变换，或证明上下界有同一标准式。三行四列的 [511 条额外推导路径](engine/free-3x4-paths.jsonl)只记步骤和参数，计算时重新检查各步并求两端的标准式。离线网页不内置两行五列、六列的答案索引。

- **成功**需要完整推导。程序还核对输出同高、标准性和层级回读。只有单侧界、上下界不同或仅观察了有限个展开项时，均不据此报出结果。
- **尚未解决**表示输入合法，当前已实现的规则和搜索预算没有给出完整推导。搜索并不穷尽所有可能的纸面证明。这个提示也不意味着该表没有标准式。
- **输入有误**说明格式、地址、祖先条件或层级不合法。修改输入、停止计算和运行出错都会清除旧答案。计算中断和资源不足另行提示。

前两种算法已经在 Lean 里形式化。第三种包含下面列出的纸面证明，只有部分推导可由 Lean 独立核验。网页执行 Python 实现。标准性和回读检查不能独立证明等秩，规则名也只是查阅推导的线索。

## 任意连接版的阶段结论

高度为 $h$、宽度为 $n$ 时，第 $i$ 列每格独立取 $0,\ldots,i-1$。一共有 $(n!)^h$ 张表。标准表指从同高对角表经有限次实际展开可达的表。目标是保持高度及展开树的良基秩，列数可以改变。

**每张有限表都有唯一的同高等秩标准式。** 见 [Lean 存在性定理](../bms-levels/lean/BMCover.lean)和[实际展开秩](../bms-levels/lean/BMVerified.lean)。目前还没有任意高度、任意宽度的总换算算法。连两行任意宽度的一般情形也还没有完全解决。

### 任意高度

1. [每列至多一条正父边](proofs/free-unary.zh-CN.md)时，非零格可以在任意行，已有总算法。标准式只用第 1 行，秩严格小于 $\varepsilon_0$。
2. [逐行父链比较与标记包络](proofs/free-envelope.zh-CN.md)给出最大标记下界和最小标记上界。再结合[行号比较](proofs/free-row-le.zh-CN.md)、[周期接缝](proofs/free-stream.zh-CN.md)、[安全降行](proofs/free-demote.zh-CN.md)、[延迟补低边](proofs/free-deferred.zh-CN.md)和[整段返回](proofs/free-packet-return.zh-CN.md)，可串成[多步证书](proofs/free-network.zh-CN.md)。上下界重合就得到精确答案。
3. [前缀分界](proofs/free-frontier.zh-CN.md)可以精确判断后段仍会用到哪些低行零格来源。[有限过渡与共尾定理](proofs/free-eventual.zh-CN.md)说明，末列最高正行是 $m$ 时，至多经过 $\max(0,m-2)$ 份复制，此后每种来源的增量都是零或无限加法主项。这个统一上界可以达到。

### 两行任意列数

- 高父只取 $0,1,2$ 时，低父可以任意选择，已有[整类算法](proofs/free-dual.zh-CN.md)。其中的 2 可以换成[任意一个固定列号](proofs/free-low-prefix.zh-CN.md)。进一步，若**同时被低行和高行指向的列合计至多两列**，也能[计算总秩](proofs/free-low-layers.zh-CN.md)。
- 高目标可以有任意多个的一些已解结构包括[连续分段](proofs/free-band.zh-CN.md)、[有序高父树](proofs/free-projective.zh-CN.md)与[交错子树](proofs/free-projective-forest.zh-CN.md)。各类对跨段低边的限制见相应证明。
- 对任意两行表可[判定与 $\varepsilon_0$ 的大小关系](proofs/free-decide.zh-CN.md)。对任意分界及一组低行零格的出现次数，已有[严格低于 $\zeta_\omega$ 的精确求值算法](proofs/free-next-zeta.zh-CN.md)。取空分界和全部来源便得到总秩。分界值 $\zeta_\omega$ 的标准表是 `00 11 21 20`。更高处仍有其他规则可以适用。
- 一般情形的困难在于前缀的秩不能决定接上后文的结果。`00 10` 和 `00 01` 都表示 $\omega$，同样追加 `21` 后，前者得到 `00 11`，后者得到 `00 10 20 10`。复制时还须追踪低行来源及其排列。见[展开规则及分界例子](proofs/free-box.zh-CN.md)。

### 三行三列的两张未解表

| 输入 | 已证明的下界 | 仍缺少的结论 |
| --- | --- | --- |
| `000 011 222` | `000 111` | [Lean 已证明下界与最长对角嵌入](proofs/free-fork.zh-CN.md)，尚无匹配的秩上界 |
| `000 111 022` | `000 111 110 333 300 500` | [逐段比较给出下界](proofs/free-jchain.zh-CN.md)，尚未求出整张表的标准式 |

后一张的第 1 个展开项 `000 111 021` 和这一项的全部子项已有[逐层公式](proofs/free-jlayers.zh-CN.md)。换算器能算出 `021` 的结果，遇到 `022` 仍显示“尚未解决”。

### 有限范围的核对

| 行 × 列 | 默认求解器有答案 / 全部 | 尚未解决 | 不同标准式 |
| --- | ---: | ---: | ---: |
| 2 × 4 | 576 / 576 | 0 | 82 |
| 2 × 5 | 14,400 / 14,400 | 0 | 521 |
| 2 × 6 | 518,400 / 518,400 | 0 | 3,907 |
| 3 × 3 | 214 / 216 | 2 | 40 |
| 3 × 4 | 10,568 / 13,824 | 3,256 | 455 |

[五列索引](engine/free-2x5.json)保存了输入、标准式和规则。[六列压缩索引](engine/free-2x6.tsv.gz)的每行依次为输入、标准式和求解路径，制表符分隔。六列最长输出为 60 列，另有 [640 张难例回归记录](engine/free-2x6-answers.tsv)。[详细核对记录](proofs/free-bms.zh-CN.md)列出实际展开、删除单边及等秩变换的检查范围。

两行七列按种子 `7265143` 无放回抽取 5,000 张，算出 4,997 张。换算器不设六列上限。这次抽样中未解的三张为

```text
00 11 22 10 02 44 20
00 11 22 20 13 44 05
00 10 21 33 20 54 44
```

三行三列和三行四列中，[Lean 比较证书](proofs/free-network.zh-CN.md)分别核验了 122 张和 3,157 张。这些数已经包含在表中的成功数内。其余结果使用了尚未全部形式化的规则。另对三行四列核对了 28,904 个能独立求值的实际展开项，均严格低于原表，同一张表的已求值展开项按指标严格递增。

## 命令行与复核

下列命令从 `bms-free` 目录运行。换算器只用 Python 标准库，建议 Python 3.12 或 3.13，保留默认断言。

```sh
python -B engine/converter.py --mode levels "()(1,1)(2,2,1)"
python -B engine/converter.py --mode parents "()(1)(2)(3,1)"
python -B engine/converter.py --mode free 000 111 021 --trace
python -B engine/converter.py --mode free 000 111 022 --json
```

默认模式为 `free`。省略矩阵可从标准输入读取，按行输入加 `--rows`。返回码 0 表示成功，2 表示尚未解决，3 表示输入有误。`--json` 的 `status` 分别为 `ok`、`unknown`、`invalid`，只有成功才有 `parents`、`levels` 和 `rules`。运行异常单独报错。

```sh
python -B tests/converter_test.py
python -B tests/converter_test.py --full --jobs 4
python -B engine/check_free_census6.py
python -B engine/check_free_sample.py 7 --count 5000 --seed 7265143 --workers 2
python -B engine/check_free_solver.py 3 4 --budget 3 --deep 1
node tests/offline.mjs
```

`--full` 重算两行四列、五列、六列难例和三行三列、四列，并交叉核对三行比较路径。`check_free_census6.py` 检查完整六列索引，重算全部六列表可加 `--build --workers 4`，用时较长。Node 脚本使用 Node 24 自带模块，在隔离环境中实际执行网页内的 WebAssembly 和求解器，对比本机 Python，并用模拟页面控件检查切换、中止和旧结果失效。

### Lean 与网页重建

按[标记父项 Lean 说明](../bms-parents/lean/README.zh-CN.md)完成两个前置项目的默认构建，保留仓库中的相对目录。再运行以下命令以编译 [72 个任意连接版模块](engine/free-lean)并复核三行证书。

```sh
python -B engine/free-lean/build.py --jobs 2
python -B engine/check_free_network.py 3 3 --lean
python -B engine/check_free_network.py 3 4 --lean
```

修改求解器或网页源码后，从固定版本的 Pyodide 包重建。构建脚本在读取压缩包前校验 SHA-512。运行环境来源和许可见 [NOTICE](web/NOTICE.txt) 与页面底部的“运行环境与许可”。

```sh
npm pack pyodide@0.27.7 --ignore-scripts
python -B web/build.py pyodide-0.27.7.tgz
node tests/offline.mjs
```
