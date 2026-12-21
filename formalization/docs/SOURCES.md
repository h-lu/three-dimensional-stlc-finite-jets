# 公开接口核查

检索时间为 2026-12-19 UTC。下列版本用于比对。证明库的唯一直接外部依赖仍是固定的 Mathlib。只查询公开项目名与通用数学术语，没有发送本项目源码或论文。

## OpenAI Math

[lean/README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/README.md)，提交 `d8a83e95f2784780115951f4e26343f0de305676`，Lean 4.34.1，[Apache-2.0](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE)。根目录递归树有截断，另取 Analysis、Dynamics、MeasureTheory、ModelTheory 和 Topology 子树按名称筛选，并核对下列源码。

* [LocalFlow/Existence.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Analysis/LocalFlow/Existence.lean) 的 `OAI.Analysis.LocalFlow.exists_smooth_local_solution` 在实 Banach 空间要求 `ContDiff ℝ ∞ W`，参数、时间、状态联合光滑，给出共同时间邻域内逐点可导的光滑解族。[Uniqueness.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Analysis/LocalFlow/Uniqueness.lean) 的 `eqOn_of_initial_value` 同属此设置。可供常值顶点词的连续依赖参考，不能推出对任意可测控制的结论，也没给出实解析流。
* [TaylorBound.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Analysis/BiholderTransport/Calculus/TaylorBound.lean) 的 `OAI.WeakMTWTransport.compact_parametric_second_order_remainder` 对紧参数、实值函数、局部二阶光滑且二阶导在基点联合连续给出一致二阶小余项。原文件仅导入 Mathlib。将其存入忽略目录，末尾追加该声明的 `#print axioms`，在本分支用 `lake env lean .lake/TaylorBound.lean` 等效的固定 Lean 路径试编译成功，输出只有 propext、Classical.choice、Quot.sound。未导入项目。这里还需要所有阶的向量值估计。
* [CompactContDiffOnDerivativeBound.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/MeasureTheory/FalconerCompletion/Angular/CompactContDiffOnDerivativeBound.lean) 中的 `compact_contDiffOn_derivative_bound` 对开集内的紧集统一界定至 m 阶的导数。其依据 `IsCompact.exists_bound_of_continuousOn` 可直接使用。
* [比较器配置示例](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/LipschitzHilbert.json) 分开记录命题、证明与三项允许的公理。这里只借鉴独立命题检查方法。

## Anthropic Formal Math

[仓库](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md)，提交 `6bb031d7ecd6f25331359cd20e5d4333f389da9b`，[Apache-2.0](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/LICENSE)。按 ODE、Lipschitz、Taylor、analytic 等名称核查相应路径。[GenF/Taylor.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/proof/rates/GeneralPieces/GenF/Taylor.lean) 属 Lean 4.33.1 项目。`Low.mul` 和 `Low.iterate` 是多元形式幂级数的系数消失阶，不能提供局部半径或范数误差。[comparator-check.sh](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/.github/scripts/comparator-check.sh) 展示了固定工具链、独立声明和导出证明复验的分工。脚本只读，未运行其工作流。没有找到可直接调用的可测短时流。

## Palomar

[注册表](https://palomar-registry.org/)、[PalomarPolicy](https://github.com/PalomarRegistry/PalomarPolicy/blob/2b00c548f7876b418fef2527635f158a73c07948/CONTRIBUTING.md)，政策版本 `2b00c548f7876b418fef2527635f158a73c07948`，[CC0](https://github.com/PalomarRegistry/PalomarPolicy/blob/2b00c548f7876b418fef2527635f158a73c07948/LICENSE) 仅针对政策文本等。条目以固定提交、独立声明、比较器、允许公理和内核复验为核验对象。注册不代表库已可导入。本项目不投稿，不调用 Actions，也不把本地 leanchecker 验证说成通过 Palomar。

* [PALOMAR-2026-10-19-000002 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-19-000002&version=1) 的 [Solution.lean](https://github.com/MrGodfrey/LeanForCriteriaForLinearStochastic/blob/c088eb9943197e88c4b046223239d4c4f0180513/formalization/Solution.lean) 为 [Apache-2.0](https://github.com/MrGodfrey/LeanForCriteriaForLinearStochastic/blob/c088eb9943197e88c4b046223239d4c4f0180513/LICENSE)，Lean 4.35.0-rc2。`LinearStochastic.Palomar.classification` 和 `ito_unique` 针对常系数线性随机系统、布朗驱动和 Itô 积分，不适用于这里的非线性确定性系统。
* [PALOMAR-2026-09-22-000001 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-09-22-000001&version=1) 的公开索引列出 `PalomarChallenge.lean`，针对五维显式多项式 ODE 的吸引子，未核实代码许可，不取用。
* Palomar 的实时筛选 API 在本环境未返回数据。上面两条来自可检索的公开注册页面和 GitHub，不能据此断言不存在其他条目。

## Mathlib、LeanSearch 和公开控制库

* [Mathlib 固定版](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean)，Lean 4.36.0，Apache-2.0。可运行 `lake env lean scripts/Interfaces.lean`。已实际编译向量原函数的几乎处处微分、绝对连续且导数几乎处处为零则为常值、以及坐标投影。`IsPicardLindelof.continuousOn` 要求每个固定状态下时间连续，`ODE_solution_unique_of_mem_Icc_right` 要求处处右导数。选用 [LebesgueDifferentiationThm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean)、[AbsolutelyContinuousFun](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean) 和 [HasFPowerSeriesAt.isBigO_sub_partialSum_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean)。
* [LeanSearch](https://leansearch.net/) 首页和 [客户端](https://github.com/leanprover-community/LeanSearchClient/blob/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9/LeanSearchClient/Syntax.lean)可读，客户端许可 Apache-2.0。尝试 Picard–Lindelöf 及原函数几乎处处可导检索，动态结果不可读，沙箱外查询未获执行，未将其计为命中。逐个核对了本地固定库的源码与类型。
* [ControlLib/PicardLindelof.lean](https://github.com/AnandGokhale/ControlLib/blob/cbfea176559f90cd7be9efd7d2f98e78273652ef/ControlLib/ODEs/PicardLindelof.lean)，Lean 4.36.0，Apache-2.0。`exists_isIntegralCurveOn_Icc` 要求联合连续及全局一致空间 Lipschitz。该接口强于当前的局部空间条件和可测时间条件。

## 指定四维版本

[Paper.lean](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/Paper.lean)、[Audit.lean](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/Audit.lean)，提交 `b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5`，Lean 4.34.0-rc2，[Apache-2.0](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/LICENSE)。`Paper.endpoints` 为四维、两输入、NullMeasurable、几乎处处闭立方体；`Paper.jets` 逐次取坐标偏导。`Paper.endpoints_eq` 把该语义与内部坐标路径连接。[Join.lean](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/STLC/Join.lean) 的 `Lip.join` 可作标量拼接参考，`Arc.join` 已绑定特定动力学。[Inspect.lean](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/verification/Inspect.lean) 从模块取全部声明，遍历类型和证明项中的常量并检查公理。审查核验与数学证明分离。
