# 冻结对象与依赖

唯一目标是标签 `stlc3-131p-author-revision-v1` 的 `paper-main-3d-revised/intro.tex` 和 `main.pdf` 第 2–3 页，定理 1.2。PDF 共 131 页，SHA-256 为 `9e1c7fceb678496c2952f25460d9d7a1956a2d567b7974884c49ab5265f1b771`。保留全部原文，代码采用 Apache-2.0，论文不随代码重新授权。

| 论文 | Lean 中的含义，命名空间 STLC3 |
|---|---|
| (1.1) | `System m` 的场在原点解析，代表局部芽。`State` 为三维 EuclideanSpace。漂移平衡是目标中的显式前提。输入指标为 Fin m，含 m=0。 |
| 可接受控制与解 | `Admissible` 只看 [0,τ] 上的 Lebesgue 可测性和逐点闭立方体约束。`System.Solves` 要求向量绝对连续，向量微分方程在限制测度下几乎处处成立。`PaperCheck.measurable_iff` 和 `PaperCheck.endpoints_eq` 核对可测性与端点集。 |
| 定义 1.1 | `System.reachable` 取所有 0 ≤ τ ≤ T 的真端点。`System.STLC` 使用三维内部和每个充分小的正 T。 |
| (1.2) | `System.SameJet X Y N` 比较漂移和每个控制场 0 至 N 阶全 Fréchet 导数。[`System.sameJet_iff_mixed`](../STLC3/Jets.lean) 证明这与相应坐标混合偏导逐一相等双向等价。 |
| (1.3) | `System.PowerBall` 一次选取 c,p,T₀，使用实幂与欧氏开球。 |
| (1.4) | `System.JetPersistence` 在 Y 之前选正整数 N。Y 有自己的 STLC 阈值，零阶相等保证其漂移平衡。 |
| 定理 1.2 | [`STLC3.theorem_1_2`](../STLC3/Theorem12.lean) 直接证明 [`STLC3.Theorem_1_2`](../STLC3/Statement.lean)。 |

独立于证明库的 [PaperStatement.lean](../scripts/PaperStatement.lean) 直接量化漂移场、有限族输入场和实解析性。它把可测性写成每个 Borel 集的原像与时间区间相交后在 Lebesgue 完备化下可测，把轨迹方程、真实端点和扰动后的时间阈值逐项展开。`PaperCheck.statement_iff` 证明此表述与原目标双向等价，`PaperCheck.verified` 将主定理应用于此表述。

## 数学依赖图

箭头表示论文中的数学依赖。Lean 的最终合并次序见[证明索引](PROOFS.md)。其中图的论证已经用于 `Frame.Separated.violations`，将 STLC 与幂球失败送到有限词上的违反点，再由 `forced_runs` 与 `no_runs` 得到矛盾。

* 可测控制与局部场界 → 一致短时存在、唯一性、积分方程、初值与场扰动比较 → 拼接、截断、芽的独立性。
* §2、附录 A 的顶点词及首项锥 → 排除零秩、秩一的正反轨道接触与分离、横向满秩 → 平面及一侧覆盖。首项锥为全空间时直接得到 (1.3)。
* (1.3) 失败 → §4 坏时间和中间尺度 → 利用一侧覆盖禁止带正增量的返回。§4 所需的受限解析选择、量化和预备结论见证明索引的解析几何部分。
* §§5–9、附录 B–M 的切口初值、近返回、两场比较 → 正反最小高度的排序。§§10–13 和附录 N 的独立价格与二次变分 → 失效时可强制的重复。
* §§14–17、附录 O–Q 的区间估计和括号输运 → 局部次数界。§§18–21 的快轴及可比尺度、§§22–27 的不平衡尺度和转折排序 → 排尽重复，得到 §3 的图命题。
* §3 图命题 → 沿真实可测轨道的上下界，须处理投影全部落在例外集的情形 → 排除负半轴 → 与 STLC 矛盾 → (1.3)。
* (1.3) 加场的 Taylor 余项和短时流比较 → (1.4)。除 §2 的一侧覆盖证明外，可从最后时段开始反向选择趋零的修正时段，并用同一可测控制的真实解证明极限端点精确相等。此路线需要处理无穷拼接，不能用可达集的闭包替代。
* (1.3) 与 (1.4) → 定理 1.2。

## 依赖核查

使用 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，传递包固定在 lake-manifest.json。
Mathlib 的 `IsPicardLindelof.continuousOn` 要求时间连续，不能直接作用于这里的可测输入。
`AbsolutelyContinuousOnInterval` 可直接用于向量路径。
本机 Palomar 四维条目 `694312c2` 的 `Challenge.lean` 将状态与控制分别固定为四维和二维，`Trajectory` 使用坐标方程和指定多项式。没有将该文件或其挑战声明作为依赖。

另核对了用户指定的公开四维版本 [Paper.lean](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/Paper.lean) 与 [Audit.lean](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/Audit.lean)。其 `Paper.endpoints` 使用四维欧氏空间与两个实控制，`Paper.mixed` 为逐次坐标求导，`Paper.check12` 是指定四维多项式场的对数渐近。可参照核对向量语义，不能套用其结论。公开 Palomar 检索中找到的[线性随机可控性条目](https://palomar-registry.org/entry?id=PALOMAR-2026-10-19-000002&version=1)处理不同方程。本次检索没有定位到符合这里假设的现成三维证明。
