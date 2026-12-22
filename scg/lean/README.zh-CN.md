# SCG 与 SSCG 的 Lean 4 证明 · [English](README.md)

从 [`SCG.GMT.results`](SCGResults.lean) 开始读。它把两种图能达到的最大序型、BM4 矩阵严格前段的序型、显式坍缩值，以及与 BM4 原生快速增长层级的增长率比较合在一起。

[主结论](../README.zh-CN.md) · [定义与具体上下界](../DETAILS.zh-CN.md)

## 复核

安装 Git、Python 3.10 或更高版本，以及带 Lake 的 Lean **v4.36.0**。仓库中两个 BMS 换算器使用的工具链版本与此处不同。从仓库根目录运行

```sh
cd scg/lean
python verify.py --setup
```

[`verify.py`](verify.py) 先核对 [SHA256SUMS](SHA256SUMS)，把固定版本的源码取到 `.deps/`，用 Lake 获取所需的 Mathlib 缓存，再按依赖顺序调用 Lean。从源码编译的 **3,734 个模块**包括 GraphMinor 的 2,586 个模块、BM4 的 12 个基础模块、本目录的 1,136 个模块。Mathlib 和相关工具库使用缓存。GraphMinor 中仅用于出题的占位模块不在依赖范围内。

最后一个模块打印 21 项指定定理的公理报告。脚本逐项确认报告齐全，只允许出现 `propext`、`Classical.choice`、`Quot.sound`，同时检查中间模块打印的公理报告。成功时末尾显示 `OK.` 和汇总数字。

| 用途 | 在 `scg/lean` 中运行 |
| --- | --- |
| 依赖已就绪，从源码重编 | `python verify.py` |
| 利用可信的本地编译结果继续中断的构建 | `python verify.py --resume` |
| 降低内存占用 | `python verify.py --jobs 1` |
| 仅核对源码校验值 | `python verify.py --check-files` |

全新构建可能需要数小时。默认同时运行两个 Lean 进程，输出目录为 `.build/lean`。用 `--output` 指定其他目录，`--verbose` 显示编译器输出，`--lean` 指定编译器。已有依赖时，`--graph-minor` 和 `--bm4` 分别接受两个仓库的根目录，修订须与下方相符。使用 GraphMinor 目录中的 Mathlib 依赖。`--resume` 比较源码与依赖的时间戳，每次仍重编 `SCGResults.lean`。独立复核时建议指定新的输出目录。

部分模块为兼容旧版 Lean 沿用了一些旧名称。加上 `--verbose` 可能看到弃用或代码风格警告。编译错误、未完成的证明和额外公理都会使检查失败。

## 定理索引

除写明完整名称的条目外，下表中的声明都在 `SCG.GMT` 命名空间中。

| 声明 | 已核对的内容 |
| --- | --- |
| [`answer`](GM/Exact.lean) | 13 列的原始数值、两个图秩相等、BM4 严格前段与坍缩值 |
| [`maximal_answer`](GM/OrderType.lean) | 两种图序都有达到该秩的良序线性扩张 |
| [`SCG.Hardy.Native.endpoint_array` 和 `step_array`](HardyGM/NativeFGH.lean) | 递归使用的数组与 BM4 的实际展开一致 |
| [`both_growth`](SCGResults.lean) | 允许固定有限层的输入放缩后，两个图函数分别与 $F_\alpha$ 互相控制 |
| [`fgh_strict_bounds`、`fgh_sandwich`、`fgh_three`、`fgh_four`](HardyGM/SCGFast.lean) | 共同的有限层、包含零的比较，以及明确取第 3、4 层的版本 |
| [`fgh_square` 和 `fgh_sqrt_bounds`](HardyGM/SCGSquare.lean) | 下界所需的二次输入，以及保持图函数输入不变的双边界 |
| [`scg_sandwich`](HardyGM/SCGSandwich.lean) | 与 Hardy 层级的相应比较 |

## 证明路线

1. **图序。** [SCGGraph](SCGGraph.lean) 给每个顶点三个端口。端口配对表示边，闲置端口为对合的不动点。[SCGSubdivision](SCGSubdivision.lean) 证明嵌入关系与细分包含一致。[GM/WellFounded](GM/WellFounded.lean) 和 [GM/Unconditional](GM/Unconditional.lean) 证明两棵坏序列树良基且根秩相等。
2. **BM4 和序型下界。** [SCGMatrix](SCGMatrix.lean) 验证实际展开能生成该矩阵。[SCGNative](SCGNative.lean) 把严格前段与森林上的序对应起来，[SCGEndpointValue](SCGEndpointValue.lean) 计算坍缩值。[SCGSlices](SCGSlices.lean) 给出共尾切片。[SCGRelayBound](SCGRelayBound.lean) 将各切片编码为图，并证明图的嵌入蕴含相应源记号的序关系。
3. **序型上界。** [SCGOrdinalCuts](SCGOrdinalCuts.lean) 把问题化为对每个 $p\ge5$ 分别控制排除 $K_p$ 子式的简单图类。对每个这样的 $p$，存在 $n$ 使该类的秩至多为 $\psi_0(\Omega_\omega\cdot\Omega_3+\Omega_{n+1})$。这些界在[端点下共尾](SCGEpsilon.lean)。[GM/PlanarGoal](GM/PlanarGoal.lean) 把问题归约到平面情形。[GM/ThinSharp](GM/ThinSharp.lean) 区分有界多个例外和可重复使用的标号。[GM/GlobeBound](GM/GlobeBound.lean) 处理球面分支，[GM/Exact](GM/Exact.lean) 合并上下界。
4. **达到最大值。** [GM/Interval](GM/Interval.lean) 找出整段编码，使其中每张图都包含给定的图。[GM/FullCopy](GM/FullCopy.lean) 拼接各段，得到整个序数的单一编码。[GM/GraphClasses](GM/GraphClasses.lean) 用主下集表示互相嵌入的等价类。[GM/Maximize](GM/Maximize.lean) 规定编码的先后关系，再将其扩张为良序。
5. **长度下界。** [NativePack](HardyGM/NativePack.lean) 把尚未执行的递归调用编码为树。[NativeUnroll](HardyGM/NativeUnroll.lean) 将计算展开成严格下降序列，即使后继步引入多个调用也保持下降。[DirectLower](HardyGM/DirectLower.lean) 将其转为简单图的坏序列，首项允许的顶点数取 $(94(n+43))^2$ 即可。
6. **长度上界。** [NativeRoute](HardyGM/NativeRoute.lean) 把受控下降与 BM4 递归作比较。一次迭代覆盖下一项的大小，再一次迭代继续下降。[SCGHeight](HardyGM/SCGHeight.lean) 和 [NativePolynomial](HardyGM/NativePolynomial.lean) 将所需指数塔的高度控制在 $d(n+1)^{16}$ 以内。[SCGNativeBounds](HardyGM/SCGNativeBounds.lean) 得到最大长度的上界。[SCGRescale](HardyGM/SCGRescale.lean) 与 [SCGFast](HardyGM/SCGFast.lean) 把两个方向的放缩统一到同一有限层。

## 来源与许可

- [mahdi-jfri/GraphMinor](https://github.com/mahdi-jfri/GraphMinor/tree/6b9cb9ddc400e857e358d92034f1211eb2ca7bee) 固定在 `6b9cb9ddc400e857e358d92034f1211eb2ca7bee`。改写的模块保留原始来源说明，附 [Apache 2.0 许可文本](GM/LICENSE-GraphMinor)。
- [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) 固定在 `fd800eccc0d345f9d23dddbe86781d92c0de86b0`，提供 BM4 的定义和引理。
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，其余依赖按 [GraphMinor 清单](https://github.com/mahdi-jfri/GraphMinor/blob/6b9cb9ddc400e857e358d92034f1211eb2ca7bee/lake-manifest.json) 获取。
