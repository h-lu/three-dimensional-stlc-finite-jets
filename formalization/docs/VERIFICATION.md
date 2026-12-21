# 三维定理 1.2 的 Lean 核验

2026-12-21，`bash scripts/check.sh --clean` 通过，退出码为 0。项目从空构建目录重编译，零警告、零错误。`leanchecker --fresh` 已完成总入口及导入依赖的内核重放。

## 主证明

[`STLC3/Theorem12.lean`](../STLC3/Theorem12.lean) 中的主声明使用 [Statement.lean](../STLC3/Statement.lean) 中原有的封闭命题。

```lean
theorem theorem_1_2 : Theorem_1_2 := by
  intro m X hX hst
  have hball := hst.powerBall hX
  exact ⟨hball,hball.jetPersistence hX⟩
```

在 `STLC3` 名字空间内，目标展开为

```lean
∀ (m : ℕ) (X : System m), X.drift 0 = 0 → X.STLC → X.PowerBall ∧ X.JetPersistence
```

| 待核内容 | 证据 |
|---|---|
| 输入场、控制与真端点 | [PaperStatement.lean](../scripts/PaperStatement.lean) 的 `measurable_iff`、`endpoints_eq` 从区间内原像的 Lebesgue 可测性和逐点立方体约束出发，核对所有绝对连续解在 `0 ≤ τ ≤ T` 时的端点。 |
| 整球量词 | [ReachableBall.lean](../STLC3/ReachableBall.lean) 的 `System.STLC.powerBall` 从漂移平衡和 STLC 得出整球结论。`PaperCheck.ball_iff` 核对同一组正实数 `c, p, T₀` 适用于每个 `0 < T < T₀` 和半径 `c * T ^ p` 的球中所有点。 |
| 扰动量词 | [Jets.lean](../STLC3/Jets.lean) 的 `System.sameJet_iff_mixed` 和 [Transfer.lean](../STLC3/Transfer.lean) 的 `System.PowerBall.jetPersistence`。先固定正整数阶数，再量化相同输入维数的解析系统，比较漂移与全部输入场从零阶到该阶的混合偏导。时间阈值在扰动系统之后选择。 |
| 完整结论 | `PaperCheck.statement_iff` 证明按上述公式写出的命题与 `STLC3.Theorem_1_2` 等价。`PaperCheck.verified` 用主定理给出该命题的证明。 |

## 复核命令

在公开仓库的 `formalization/` 目录获取固定依赖后运行

```bash
bash scripts/check.sh --clean
```

[check.sh](../scripts/check.sh) 先核对公开 PDF、主定理 LaTeX 陈述、依赖版本与源码。它在 `.lake/verify.*` 下新建空的项目构建目录，仅复用固定的依赖包。项目源码、工具链文件、配置与核验脚本均链接回当前工作树。全量构建采用 `lake --wfail build`，随后运行接口核对、原文公式核对、[Check.lean](../scripts/Check.lean) 和 [Inspect.lean](../scripts/Inspect.lean)，并比对所有源码模块与实际导入模块。最后用同一工具链的 `leanchecker --fresh -v STLC3` 从空环境重放总入口及其导入的声明。此项使用 Lean 自身内核。

单独查看主定理实际使用的传递依赖时，可在已经构建的目录运行

```bash
lake env lean scripts/MainDependencies.lean
```

[MainDependencies.lean](../scripts/MainDependencies.lean) 从主证明项出发，沿内核常量类型及其值中的引用遍历，打印到若干关键声明的路径。全库检查则以所有本项目声明为起点，检查本地声明的类别并拒绝超出允许范围的传递公理。

## 本次记录

| 对象 | 核对值 |
|---|---|
| 公开预印本 | 125 页版；第 1.2 定理 LaTeX 文字与原验收版本逐字节一致 |
| 当前公开论文 PDF 的 SHA-256 | `3049bee1d8a2bd03281637ff2368f276ec5f07a4b26886c2c08fcf57014270be` |
| 标题更新前的原验收 PDF SHA-256 | `bf9becb3a95ac0eb0d2f03b10344b9fc46fc627351c68f784e250e59908ab41f` |
| 公开第 1.2 定理 LaTeX 陈述 SHA-256 | `0319a143cae905a6b35f87a6c2952fe5d5d3d01912cbb7ad4feae3cc26f16332` |
| 原始 Statement.lean 的 SHA-256 | `5865fc1420b2a6c94711311d44662ddf6617466fae3655649fb9d455ceeaa003` |
| Lean | 4.36.0，`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 主证明传递依赖，含主项 | 77,632 个常量，其中 1,931 个项目模块贡献 17,802 个声明，含 13,828 个定理条目 |
| 全库审计 | 1,968 个项目模块，23,030 个声明，含 16,228 个定理条目。传递依赖共 83,203 个常量 |

本次核验于 05:53:30 UTC 开始，06:34:27 UTC 结束。源码、构建日志、生成的 `.olean` 和导入环境各自给出 1,968 个互不重复的项目模块，四份清单一致。锁定的九个依赖包版本与清单逐一相符。公开版第 1.2 定理陈述与本地核验时的论文版本逐字节一致；此后仅更换论文标题、页眉短标题和 PDF 标题元数据。定理陈述与 Lean 证明源码不变。

核验脚本对项目 Lean 源码扫描了 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide`、`implemented_by`、`extern` 和 `partial`。扫描与内核常量审计均通过。全部 1,706 条公理查询输出都只列出 `propext`、`Classical.choice`、`Quot.sound`。主定理的依赖路径在常规构建和空目录构建中输出一致。

主项及整球定理的直接查询输出为

```text
'STLC3.System.STLC.powerBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC3.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

完整日志中构建、论文公式核对与最后的内核重放摘录如下。

```text
Build completed successfully (10344 jobs).
'PaperCheck.statement_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperCheck.verified' depends on axioms: [propext, Classical.choice, Quot.sound]
Main theorem STLC3.theorem_1_2 : STLC3.Theorem_1_2
Project totals 1968 modules 23030 declarations 16228 theorem entries
Transitive constants 83203
Axioms #[propext, Classical.choice, Quot.sound]
Dependency audit passed
Module coverage passed for all 1968 modules
replaying STLC3 with --fresh
Lean kernel replay passed (leanchecker --fresh STLC3)
Mon Dec 21 06:34:27 UTC 2026
exit 0
```

完整输出可在公开 GitHub Actions 的 Lean 工作流中查看，或按上面的命令重新生成。

为核对证明源码的版本，在根目录按下列顺序汇总每个 Lean 模块的 SHA-256。结果为 `a1fb6f2e61be172db3eab93c3e09b09bcd8ff35648c655bcb570918107ecc4f9`。

```bash
{ printf '%s\n' STLC3.lean; find STLC3 -type f -name '*.lean' | LC_ALL=C sort; } | xargs sha256sum | sha256sum
```
