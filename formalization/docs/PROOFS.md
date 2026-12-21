# 论文与 Lean 证明对照

## 主定理和证明入口

[`STLC3.theorem_1_2`](../STLC3/Theorem12.lean) 直接证明 [`STLC3.Theorem_1_2`](../STLC3/Statement.lean)。[验收记录](VERIFICATION.md) 给出重编译、公式核对、公理审计和内核重放的复核方法。以下名称省略最外层的 `STLC3`，系统相关声明多在 `STLC3.System`。

| 证明环节 | 关键声明 | 输入和输出 |
|---|---|---|
| 真实控制与失效点 | [`Graphs.exclude_axis`](../STLC3/Graphs.lean)、[`Frame.Separated.violations`](../STLC3/Failure.lean) | 两张图的微分不等式若成立，就沿所有充分短的可测轨迹排除一条半轴。故在 STLC 假设下，相应失败点必须存在。 |
| 从系统到有限词 | [`Hierarchy.Family.forced_runs`](../STLC3/PowerRun.lean) | 漂移平衡、STLC 和整球下界的否定，先给出正反两个固定流盒族。任给两套有限测试幂和连续组数，每个充分大的周期数都迫使至少一个方向出现实际极值族。 |
| 长区间与可比尺度 | [`Window.fast_group`](../STLC3/FastGroup.lean)、[`Window.not_long`](../STLC3/LongCriterion.lean)、[`Stable.separated`](../STLC3/ComparableBound.lean) | 在原极值段的流盒中变换状态、协态和投影面积，得到统一次数界。排除长驻留与可比尺度后，仅余分离幂次的情形。 |
| 分离幂次 | [`Zone.decreasing`](../STLC3/RadiusDirection.lean)、[`Sorting.no_rise`](../STLC3/NoCoefficientRise.lean)、[`Sorting.impossible`](../STLC3/InwardConclusion.lean) | 排除零主项和半径增加。半径减小时，同一坐标中的重复上升与前缀替换矛盾。无上升区间内，公共非零系数与纵向费用下界又相矛盾。 |
| 统一计数 | [`Stable.short`](../STLC3/StableLength.lean)、[`Hierarchy.Family.no_runs`](../STLC3/RunBound.lean) | 先固定有限指数表，再依次给出整组数、每组周期数和价格比的界。这些界不依赖随后出现的控制列表。 |
| (1.3) | [`System.STLC.powerBall`](../STLC3/ReachableBall.lean) | 对正反两方各取有限指数表，再同时选取足够大的组数、周期数和价格比。于是两方都不可能出现 `forced_runs` 所要求的极值族，排除否定假设。 |
| (1.4) | [`System.PowerBall.transfer`、`System.PowerBall.jetPersistence`](../STLC3/Transfer.lean) | 先选统一的正整数阶数，再取任意匹配的扰动系统。反向修正配合 [`backward_chain`](../STLC3/BackwardChain.lean) 给出精确的真实端点。 |

## 定义和基础结果

| 位置 | 模块与声明 | 范围 |
|---|---|---|
| 定义 1.1 | [Statement](../STLC3/Statement.lean)、[Reachable](../STLC3/Reachable.lean) 的 `stlc_iff_all`、`SameGerm.reachable_eq` | 原定义等价于任意正时间的内部条件。代表场只要在原点附近相等，真实可达集就对所有充分小时间相等。 |
| (1.1)、(2.4) | [Bounds](../STLC3/Bounds.lean)、[Estimates](../STLC3/Estimates.lean)、[Flow](../STLC3/Flow.lean) 的 `Region.uniform_flow`、`solve_at`、`Solves.integral`、`Solves.flow_increment`、`Solves.compare` | 统一时间内，允许指定初点、终点或中间点。闭球上的连续路径不动点构造真实解，首次越界估计约束所有解。 |
| (1.2) | [Jets](../STLC3/Jets.lean) 的 `sameJet_iff_mixed`、`SameJet.velocity_bound` | 混合坐标偏导等价于各阶多线性导数，速度差在整个控制立方体上一致为 O(‖q‖^(N+1))。 |
| (1.3) → (1.4) | [Segments](../STLC3/Segments.lean)、[BackwardChain](../STLC3/BackwardChain.lean)、[Transfer](../STLC3/Transfer.lean) 的 `exact_time`、`backward_chain`、`PowerBall.transfer`、`PowerBall.jetPersistence` | 对满足 (1.3) 的所有 X，先固定阶数再取 Y。自终点向前逐段修正，拼接信号后只解一次反向方程，以唯一性和连续性证明起点为零。独立于命题 2.3 的词覆盖。 |
| §2 | [Vertices](../STLC3/Vertices.lean)、[Concatenation](../STLC3/Concatenation.lean) | 任意有限输入，保留同场的不同标签，顶点系数与立方体控制互换。真实解拼接和恒定输入的二阶误差。 |
| 定义 2.1 的用途 | [Directions](../STLC3/Directions.lean)、[UniformRate](../STLC3/UniformRate.lean)、[FullCone](../STLC3/FullCone.lean) | `Direction` 允许所有可测轨道达到任意相对精度，`direction_of_leading` 接收具有首项和线性时间界的路径。`powerBall_iff_full` 证明这种方向充满全空间等价于 (1.3)。未将这种锥与原文的解析词锥等同。`initialSpace_top` 证明满输入秩情形，`STLC.initialSpace_ne_bot` 排除零秩。 |
| 命题 2.3 的单侧覆盖用途 | [Inverse](../STLC3/Inverse.lean)、[Patch](../STLC3/Patch.lean) | `halfspace_cover` 从平面和正方向推出斜率有界的单侧闭球覆盖。用可测轨道，得到真实端点。原文另有统一有界词长的要求。 |
| 命题 3.1 的结论形式、引理 3.2 | [Comparison](../STLC3/Comparison.lean)、[Residual](../STLC3/Residual.lean)、[GraphEstimate](../STLC3/GraphEstimate.lean)、[Graphs](../STLC3/Graphs.lean) | `Graphs` 逐项给出图的性质。`Graphs.exclude_axis`、`Graphs.not_stlc` 从图推出负轴排除。固定小平移，用 Fubini 交换平移与时间，再由连续性去掉平移。`ac_two_ends` 同时用两个端点控制最大偏差。`all_close` 在投影紧集上作严格改进并延拓至全体正参数。 |
| (4.1)、(4.2) | [Scales](../STLC3/Scales.lean) | `badTimes_of_failure`、`BadTimes.scale_vs_time`、`BadTimes.miss_vs_scale`。时间严格单调，所有固定幂指数同时适用。 |
| 定义 4.1、引理 4.2 | [Delete](../STLC3/Delete.lean)、[Prohibit](../STLC3/Prohibit.lean) | `compensated_of_increments` 只需累计增量与累计误差的上界。`Perturbed.delete` 容许跳跃。`BadTimes.prohibit` 和 `mass_of_error` 在半空间方向条件下给出任意子序列上的禁止返回和质量界。 |

## 分阶段的证明记录

下文保留各模块完成时的推导记录。其中“仍需”“待证”等表述指当时该步还要依赖后续的论证。原定理的合并见上表及文末第 27 节。论文中的辅助命题有时只证明后续所需的形式，或改用等价论证。主定理的假设与结论另在 [PaperStatement.lean](../scripts/PaperStatement.lean) 中逐项核对。

## 解析流、固定词与一致估计

| 位置 | 模块与声明 | 已证明的内容 |
|---|---|---|
| §2 的解析流 | [Superposition](../STLC3/Superposition.lean) 的 `analytic`、[AnalyticInverse](../STLC3/AnalyticInverse.lean) 的 `analytic_inverse` 和 `OperatorEquation.solve` | 连续路径的逐点解析代入不缩小幂级数收敛半径。Banach 空间的解析逆给出方程 z = a + A(V z) 的解析解算子和局部反向恒等式。 |
| 原方程与上述表示 | [IntegralDriver](../STLC3/IntegralDriver.lean) 的 `Signal.driver_norm`、[AnalyticResponse](../STLC3/AnalyticResponse.lean) 的 `Response.uniform` 和 `represents` | 在 [0,1] 上，用一个范数不超过 m+1 的算子对连续场值列表作加权积分。时间 T 和初值 a 足够小时，任意原解在 T·s 的值等于解析映射在 (T 倍积分算子,a) 的值于 s 的取值。 |
| 全时间区间一致余项 | [UniformTaylor](../STLC3/UniformTaylor.lean) 的 `uniform_taylor`、`homogeneous_taylor`、`coeff_bound` | 对每个 n，误差 ≤ C(T+‖a‖)^(n+1)。对零初值可按 T 的幂分组，固定同一归一化信号，系数逐阶一致有界。与分扇区的精细余项估计须区分。 |
| 恒定输入、带符号的时间 | [Evolution](../STLC3/Evolution.lean)、[SignedFlow](../STLC3/SignedFlow.lean) | `evolve_analytic`、`evolve_actual`、`evolve_add`、`evolve_inverse`、`evolve_deriv`。联合解析性、非负时长的真解等式、局部群和带符号时间的微分方程。 |
| §2 顶点词 | [Word](../STLC3/Word.lean)、[WordTrajectory](../STLC3/WordTrajectory.lean) | `Word.play` 指定每段信号。`run_actual`、`run_solves`、`run_reachable` 和 `run_taylor` 的短时界独立于词长及各段时长分配。 |
| 解析拼接 | [Average](../STLC3/Average.lean)、[WordAnalytic](../STLC3/WordAnalytic.lean) | `Average.factor` 用沿直线的导数平均作解析差分分解。`run_analytic`、`run_inverse`、`run_factor` 给出词的联合解析性、逆词与初值差的解析因子。 |
| 定义 2.1、(2.1) | [Leading](../STLC3/Leading.lean)、[WordCone](../STLC3/WordCone.lean) | `Leading.iff_remainder` 与 `wordCone_iff` 还原单侧大 O 公式。`WordCone.add`、`WordCone.smul`、`wordCone_of_mem_initialSpace` 证明凸锥与初始空间包含。`WordCone.direction` 单向进入可测方向锥。 |

## 引理 2.4 所用的解析检测

* [Exposure](../STLC3/Exposure.lean) 对每个顶点积分其可测权重，以这些非负数作为时长。`Word.play_integral` 与 `System.exposure_velocity` 给出冻结状态下的精确积分等式。
* [Blocks](../STLC3/Blocks.lean) 的 `WordRadius.partition_bound` 把 [0,T] 等分为 n 段，同时间顶点词有 n·2^m 段，端点误差不超过 4KMT²/n。`approximate_by_words` 从平衡处等待补时后应用。这个步骤仅把连续等式带回真实端点。
* [Retiming](../STLC3/Retiming.lean) 的 `normalized_endpoint` 与 [UniformScale](../STLC3/UniformScale.lean) 的 `scaled_endpoints` 把时长归一化到 s^(k+1)，端点为 s^k·a(s)。与固定解析函数 g(s,a(s)) 复合后，仍有一个对所有信号共用的解析区间。
* [Detection](../STLC3/Detection.lean) 的 `STLC.detect` 从 STLC 推出，若 g(0,·) 在原点的芽非零，对任意 k 都存在使 g(s,a(s)) 不恒为零的固定解析词。否则每个词上的零恒等式可解析延拓到公共区间，再用同时间逼近、STLC 给出的内部和解析唯一性推出 g(0,·) 的芽为零。
* [Implicit](../STLC3/Implicit.lean)、[Families](../STLC3/Families.lean)、[CommonOrder](../STLC3/CommonOrder.lean) 给出带参数隐函数、首项系数的正根变换和有限多个方向的共同阶。函数族保留归一化初值，在任意固定初值附近联合解析。正负基向量先选阶数，此后可实现沿该空间的任意解析首项参数。
* [Correction](../STLC3/Correction.lean) 的 `Frame.Horizontal.correction` 构造解析水平校正。在归一化变量 (s,a,x) 的零点附近，初值为 s^k·a，投影精确达到 s^k·x，归一化高度在 s=0 时恰为原高度。参数依赖可用于后续拼接。
* [Transverse](../STLC3/Transverse.lean) 的 `Frame.Horizontal.transverse` 证明引理 2.4。取 x=0，归一化校正映射在 s=0 的竖轴上保留原高度，故解析检测适用。接在检出词后的校正词仍为解析非负时长，端点有非零首项且投影为零。由此得到两个符号之一。此处避开了附录 A 的最大秩论证。

## 引理 2.2 与附录 A 的秩一论证

这里的轴坐标 P 是一个从三维状态到实数的线性泛函，与后续平面坐标 `Frame.P` 区别开来。曲线 q(x) 取值于三维状态且 P(q(x)) = x。两条轨道图的差已在横向空间 ker P 内。

| 原文 | Lean 证明 | 关键点 |
|---|---|---|
| 反向轨道比较 | [Orbit](../STLC3/Orbit.lean)、[Contact](../STLC3/Contact.lean) 的 `Orbit.contact` | 首项一正一反，分别是 v 和 (−1)^(d+1)·v。末段时间取比较轨道到达时间的相反数，作用在比较点上恰回原点。实际末段非负，误差经共同流映射保留首项。 |
| 沿轨道插入原点静止的场 | [Division](../STLC3/Division.lean) 的 `forced`、[Curve](../STLC3/Curve.lean)、[SlowFlow](../STLC3/SlowFlow.lean) 的 `w_factor` | 初始横坐标 x，时长 t。偏离参考图的量满足带解析系数的线性方程，强迫项可提出 x^e。逐次解析除法得到精确因子 t·x^e，余因子在零点等于沿图首项。 |
| 慢场两种符号与换图 | [CurveDifference](../STLC3/CurveDifference.lean) 的 `b_diff`、`b_orbit`、[SlowWord](../STLC3/SlowWord.lean) 的 `Orbit.slow` | 到达 ±s² 后运行 s，返回时使用改变后的实际投影。参考图相差 O(x^(e+1))，原点静止的场在两图上到 e 阶的横向系数相同。 |
| 分离与有限约束 | [Separation](../STLC3/Separation.lean) 的 `Pointed.separate`、[Orbits](../STLC3/Orbits.lean) 的 `Orbits.signs` | 无横向直线时，非零横向方向的集合凸且不含零。有限候选的凸包闭，用几何 Hahn–Banach 严格分离。每个标签和每对标签的非零首项唯一，有限个条件可合取。 |
| 最高接触阶与中间图 | [MaxContact](../STLC3/MaxContact.lean) 的 `maximum`、`MaxContact.between`、`MaxContact.shift` | D=k+1。用反向组最大、正向组最小的系数向量的中点，得到严格分离且仍在 ker P 的平移系数。 |
| 可测轨道估计 | [Barrier](../STLC3/Barrier.lean)、[ConeBound](../STLC3/ConeBound.lean)、[CurveBarrier](../STLC3/CurveBarrier.lean) 的 `Curve.obstruction` | 令 W(q)=(q−图(Pq), a(Pq))，其中 a(x)=x^D 或恒零。沿每个顶点证明 γ‖W'‖ ≤ L(W')+K‖W‖，凸组合后沿真实解几乎处处成立。若 L(W(τ))≤0，取最大范数点并分别积到此点及尾段，得 γ max‖W‖ ≤ Kτ max‖W‖。在 ker P 上取非零小向量及其反向即可矛盾。 |
| 穷尽性 | [CurveOrders](../STLC3/CurveOrders.lean)、[InfiniteContact](../STLC3/InfiniteContact.lean)、[FiniteContact](../STLC3/FiniteContact.lean) 的 `Orbits.not_pointed` | 若有一对反向轨道芽重合，取 a=0，含共同不变曲线的情形。否则取有限最大接触阶，分开低阶移动场、最高阶移动场、低阶慢场和其余慢场。 |
| 引理 2.2 | [PlaneLemma](../STLC3/PlaneLemma.lean) 的 `STLC.lineality_ge_two`、`STLC.plane` | 先取一个非零输入，用线性泛函检测并得到正负速度标签。若核中无非零双向向量，则零投影标签必静止，与前面的穷尽性结果矛盾。核与像维数相加至少为二。原输入空间是一维时得到包含它的二维子空间，整个子空间包含在解析词锥中。 |

## 命题 2.3、坐标与流的导数

| 位置 | Lean | 内容 |
|---|---|---|
| §2 退化情形的坐标 | [Orientation](../STLC3/Orientation.lean) 的 `STLC.oriented`、`Oriented.cone_iff`、`direction_iff` | 在 STLC 与幂球失败下选出二维双向平面和高度符号，原点处所有顶点速度的高度为零。解析词锥、可测幂方向锥均恰为闭上半空间。后续有限比较另需选一般位置的剪切。 |
| (2.4) 后的正逆导数估计 | [DerivativeBounds](../STLC3/DerivativeBounds.lean)、[FlowPair](../STLC3/FlowPair.lean) 的 `Parameter.estimate`、`inverse_endMap`、`uniform_derivatives` | 对每个可测控制，正逆映射在共用小球上是实际流，导数与恒等映射的差及二阶导数均有 K·T 界。使用参数方向的解析差分与零参数处的恒等映射。 |
| 命题 2.3 | [JetWords](../STLC3/JetWords.lean)、[WordCover](../STLC3/WordCover.lean)、[Slab](../STLC3/Slab.lean)、[Horizontal](../STLC3/Horizontal.lean) | `SameJet.run_bound` 的任意词端点误差为 O(T^(N+2))，`SameJet.atOrder` 传递首项。由 `compact_cover` 得 `Horizontal.slab` 的整块覆盖和 `Horizontal.move` 的逐点水平命中，均有统一有限词长界。前者的阶数在指定 Y 之前选好，后者的高度误差有 B·d·d^(1/k) 界。 |

## 计时极小化与失效点

* [Plan](../STLC3/Plan.lean)、[OfferCompact](../STLC3/OfferCompact.lean) 中每个位置有一个固定标签、价格因子和可变的非负时长。记录四元组包括真端点、切口权重、加权时长和原时长。`Chart.compact` 用末位置归纳和总时长限制得到紧性。允许起始点在给定紧集上变动，无需假定所有切口抬升点可达。
* [Price](../STLC3/Price.lean) 的 `attained_plan` 取到 §6 的计时极小值。`continuous` 给出平面点与价格的联合连续性。`lipschitz` 和 `ae_deriv` 给出全平面的 Lipschitz 界和每个价格下几乎处处可微。
* [Reverse](../STLC3/Reverse.lean) 的 `Admissible.reflect`、`Solves.reflect` 和 `flip_residual` 将反向控制与轨道还原为同一时间区间上的正向控制与轨道，同时核对改变高度符号后的残差。
* [JoinError](../STLC3/JoinError.lean) 的 `join_shift` 用正反两个可测流匹配移动后的接点。[Gain](../STLC3/Gain.lean) 的 `gain_test` 是增益下界，允许权重为零。[GapTest](../STLC3/GapTest.lean) 的 `ReturnBound.separated` 从射线命题所需的两词增益上界和小时间条件推出每对候选的间隙估计。**该上界本身仍待构造**，其中的 `ReturnBound` 把所用测试、起点移动和时长因子全部写明。
* [Gap](../STLC3/Gap.lean) 的 `Separated.gapprice`、`ordered`、`zero` 和 `small` 在逐对间隙估计下证明排序、零点归一化和小间隙处的极小词总时长与费用界。
* [Failure](../STLC3/Failure.lean) 的 `Separated.violations` 证明对每个容差 ε 存在 0 < λ < ε，使可微点中的违反集合并非零测。否则构造 `Graphs` 并用引理 3.2 排除 STLC。`fixed_letter` 先固定时间方向和顶点，再取任意小容差。此处只在可微点取违反，用于一阶变分。尚未得到局部二阶光滑性、可定义弧选择或随价格的一致结论。

## §10 的一阶变分与 §11 的位置表

* [Moving](../STLC3/Moving.lean) 的 `Minimizes.stationarity` 和 `one_sided` 固定平面偏移 h，变动评价点。只用极小处的 Fréchet 导数，不对范数在零处求导。
* [Costate](../STLC3/Costate.lean)、[Pairing](../STLC3/Pairing.lean) 沿剩余流的初值微分拉回末端协向量。`Fits.own_segment` 由流的加法公式证明配对在本段恒定。`Optimal.pairing` 对总时长约束有严格余量的所有位置给出单侧下界与正时长的等式。`Optimal.initial` 给出起始点双向变动的驻定性。
* [SmallCost](../STLC3/SmallCost.lean) 的 `small_cost`、`end_bound`、`path_bound` 把端点到图上点的距离控制在常数倍 ελ 内，并控制整段轨道。`Violation.terminal` 在固定列表和价格因子下证明，足够小容差时违反顶点在实际端点的配对低于每项负价格。
* [Idle](../STLC3/Idle.lean)、[Repeat](../STLC3/Repeat.lean) 用严格的时长余量保证零时长串附近的流恒等，得到两端状态和协向量相同。`Optimal.efficient` 由同一点的配对等式和不等式排除相邻同标签正时长段及其前面的同标签空位置。`Violation.no_idle_suffix` 排除含违反顶点的空后缀。
* [Alphabet](../STLC3/Alphabet.lean)、[Tree](../STLC3/Tree.lean)、[Stop](../STLC3/Stop.lean)、[Design](../STLC3/Design.lean) 的 `Positions.stop`、`PriceData.Optimal.design`、`Positions.forced`。取 n=B² 个循环，递归按照字母表大小下降，保留各指定位置之前的完整子表及空后缀，排除少于两个字母的停止节点。给定上下表的候选间隙与严格价格比，STLC 强制在某个方向对任意小容差出现整组指定位置，同时满足 (11) 节的各项配对界。尚待处理跨价格的一致分支、独立价格导数、切口不返回和最终重复次数界。

## §4 所需的解析几何基础

[OperatorLift](../STLC3/OperatorLift.lean)、[LiftSeries](../STLC3/LiftSeries.lean)、[FunctionalCalculus](../STLC3/FunctionalCalculus.lean)、[Companion](../STLC3/Companion.lean)、[AnalyticRemainder](../STLC3/AnalyticRemainder.lean)、[Weierstrass](../STLC3/Weierstrass.lean) 给出实解析芽的局部 Weierstrass 预备定理。对 f(x,y) 在末轴上非零的情形，`Companion.weierstrass` 得到首一多项式与非消失解析因子的乘积分解。低阶系数解析且在 x=0 时为零。`prepare` 还保留给定的阶与首项。证明先把末变量换成算子，在每个多线性槽拆成两项，范数损失至多 2ⁿ，仍有正收敛半径。缩放伴随矩阵并加一行记录商，求值泛函恢复原函数，余式投影与标量求值点无关。在标准化的零参数纤维上余式是系数向量的非零倍数，所以解析隐函数定理可用于消去余式。这个局部定理与原文对一般可定义函数使用的分胞腔预备定理有不同的前提与结论。

[Jump](../STLC3/Jump.lean)、[LocalIndex](../STLC3/LocalIndex.lean)、[SturmIndex](../STLC3/SturmIndex.lean) 从单侧符号跳跃证明实多项式的 Cauchy 指数互反公式及 Sturm–Tarski 查询公式 `Sturm.query`。指数采用两倍归一化，端点根略去，开区间内的重根只计一次。
[PolynomialFamily](../STLC3/PolynomialFamily.lean)、[StableSigns](../STLC3/StableSigns.lean)、[ParamIndex](../STLC3/ParamIndex.lean) 处理次数有界且各系数为解析芽的族。在每个解析符号最终固定的滤子上，平方首项系数作乘子进行伪除法，归纳证明指数固定。允许首项消失、次数下降或零多项式。
[RootTests](../STLC3/RootTests.lean)、[Samples](../STLC3/Samples.lean) 的 `Stable.root_pattern`、`Stable.samples`、`Stable.pattern` 同时处理有限组符号等式。用符号取值 −1、0、1 上的二次插值还原满足全部约束的根计数。加入区间端点和所有非零约束多项式的积及其导数，使每个非空开隙均有采样根。由此消去一个实变量，并保留可用于提升弧的采样多项式。这里得到的是多项式纤维的符号判别，尚需把基底上的弧提升到解析集合。

[AnalyticTests](../STLC3/AnalyticTests.lean) 的 `Sturm.project` 将上述投影判别局限到基底上有限个解析符号的合取。用超滤子跟踪一族见证点，取由其中成立的有限组合生成的较粗滤子。投影结论在后者中成立，所以能抽取有限组充分条件。

[MonicFamily](../STLC3/MonicFamily.lean)、[Depress](../STLC3/Depress.lean)、[WeightedOrder](../STLC3/WeightedOrder.lean)、[RootLimit](../STLC3/RootLimit.lean)、[RootBranch](../STLC3/RootBranch.lean) 证明 `Sturm.puiseux` 和 `Family.branch`。对正参数趋零、根值趋零的超滤子，找到一支解析参数化 (tⁿ,η(t))，使同一超滤子上最终的见证对落在该支。允许采样多项式在零参数处整个消失，先除去各系数的最大公共参数幂。Weierstrass 分解后平移首一多项式消去次高项。若剩余低阶系数不全为零芽，作一次阶乘次换参，按权重提取公因子。缩放根由 Cauchy 根界控制，极限多项式有一个非零低阶系数且次高项消失，任一根的重数严格下降。归纳只选取见证所需的实分支。

[SignPreparation](../STLC3/SignPreparation.lean)、[TestArcs](../STLC3/TestArcs.lean)、[RegularAxis](../STLC3/RegularAxis.lean)、[CurveSelection](../STLC3/CurveSelection.lean) 给出 `Sturm.analytic_arc`。对有限维实赋范空间上有限个解析芽，若某组指定符号在原点任意小邻域同时出现，则有一条过原点的解析弧在所有充分小的正参数处满足这些符号。原点本身符合条件时允许常弧。取一个对全部非零芽正则的轴，预备后投影到低一维的核。若提升时采样根趋向非零值，直接在中央纤维的同侧取径向弧。零极限用上述分支定理。这证明半解析条件的选弧，仍未覆盖任意带交替量词的受限解析公式或引理 4.3 的一致参数预备。

## §4 有限测试的比较及 §§5–6 原点源

* [FiniteTest](../STLC3/FiniteTest.lean)、[ArcBounds](../STLC3/ArcBounds.lean) 的 `FiniteTest.arc`、`BadTimes.forbid_tests` 对解析等式、不等式、欧氏范数比较和有限布尔组合选弧。若每个违反点都允许一个补偿返回，质量至少为一个严格正的解析量，时长及质量均有参数范数的正幂上界，误差在固定的小相对阈值内，则原点邻域中没有违反点。实际补偿路径可以逐点任取。沿弧代入 rₙ，时长与质量小于所需的 Tₙ 幂，Tₙⁿ 又比严格正量小。
* [TerminalJump](../STLC3/TerminalJump.lean)、[BoundedWords](../STLC3/BoundedWords.lean) 的 `Frame.Oriented.bounded_words` 对每个固定长度上限 N、每个 a > 0 统一给出原点邻域中的短时结论。真实的非零词端点 q 有 Zq + a‖Pq‖ > 0。长度阈值在这里不能放到小时间量词之后。
* [Splice](../STLC3/Splice.lean)、[Route](../STLC3/Route.lean)、[RoutePieces](../STLC3/RoutePieces.lean) 在任意起终点组合补偿路径。用指定点与积分方程之差记录前后两段的累积扰动界，允许两端有跳跃。反射保持锥常数、时长、质量与误差上界。首尾均为零时由 `Route.compensated` 回到引理 4.2 的积分条件。
* [RouteFamily](../STLC3/RouteFamily.lean)、[FamilyComparison](../STLC3/FamilyComparison.lean)、[JumpWord](../STLC3/JumpWord.lean)、[PullTests](../STLC3/PullTests.lean)、[UniformComparison](../STLC3/UniformComparison.lean) 由前述比较证明 `RouteFamily.no_return` 与 `gain_nonpos`。在两个起点都是原点时，正反路径的端点若能用正跳跃连接，则两个端点相等且两条路径的正增量总质量都为零。`JumpWord.bounded_comparison` 对固定段数上限内任意标签、独立小非负时长和允许的独立小跳跃向量给出统一增益上界零，包括空列表和退化位置。任意额外剖面的可实现性与解析参数表示尚需逐类构造。
* [OriginGap](../STLC3/OriginGap.lean) 的 `origin_separation` 和 `Positions.forced_origin` 使上文的位置结论适用于仅以原点为源的两张任意价格表。由 (1.3) 失败、STLC 与 §2 所得定向，先固定循环数、取统一小时间，再量化满足价格比的全部表。`priced_layout` 保证这样的表确实存在。射线切口与非原点源仍需 §§5–9 的比较，原点源结论不能排除路径回到切口。

## §13 的二阶必要条件及选定坐标下界

* [SecondOrder](../STLC3/SecondOrder.lean)、[KernelHessian](../STLC3/KernelHessian.lean) 的 `SecondOrder.lower` 和 `Minimizes.kernel` 沿解析变动重用移动评价点的极小性。当水平一阶变动为零时，水平位移为 O(r²)，对图函数的一阶展开误差已是 o(r²)。由此在图函数仅于该点可微时也能推出核上非负。
* [TimeCoordinates](../STLC3/TimeCoordinates.lean)、[TimeVariation](../STLC3/TimeVariation.lean) 的 `Times.represent` 保持原列表顺序、价格、时间与端点。空位置的允许双侧变分为零。`stationary`、`kernel` 和 `kernel_extended` 分别证明驻值、固定初值和沿源曲线变动的二阶条件。
* [ProjectionBound](../STLC3/ProjectionBound.lean)、[FrozenGradient](../STLC3/FrozenGradient.lean)、[PriceCoordinates](../STLC3/PriceCoordinates.lean)、[Critical](../STLC3/Critical.lean)、[PriceLower](../STLC3/PriceLower.lean) 中 `Times.critical` 从真正的极小词得到驻值及二阶条件。`price_hessian` 沿初值和法向量两项导数共同的核对驻值求导。再限制水平端点的一阶位移为零，`rank_seven` 给出余维至多七。`subh_point` 用核上非负在该子空间上作投影得到逐点界。
* [PowerUnit](../STLC3/PowerUnit.lean)、[SubH](../STLC3/SubH.lean) 用清分母换参后的正幂乘解析单位，证明 `PowerUnit.euler` 的极限和 `PowerUnit.row` 的价格导数界。`Times.subh` 证明给定这种参数族时第 13 节选定位置下界的正系数可先于小时间和例外子空间选取。带独立价格的解析族见下文。对应的非空位置不在上述逐点论证中假定有统一正的时长下界。

## §4、§11 的带参数解析选择

[LargeSet](../STLC3/LargeSet.lean)、[ParamGerm](../STLC3/ParamGerm.lean)、[GraphPoint](../STLC3/GraphPoint.lean) 用 Baire 范畴处理按参数作的任意选择。这里非贫指不能由可数多个无处稠密集覆盖。`Large.generic` 给出见证图上一点，其任意开限制都保留非贫参数集，且参数闭包包含所选参数的一个邻域。`GraphPoint.zero` 把各纤维上的零芽推广到联合零芽。

[RootCenter](../STLC3/RootCenter.lean)、[RootData](../STLC3/RootData.lean)、[RootDescent](../STLC3/RootDescent.lean)、[RootBlow](../STLC3/RootBlow.lean)、[RootInterpolation](../STLC3/RootInterpolation.lean)、[GermOrder](../STLC3/GermOrder.lean) 的 `Param.interpolate`。设在非贫参数集上逐点选定关于时间的解析根芽，方程是联合解析的，且每个参数下任意小时间有非零的方程纤维芽。则在一个非贫子集上存在同一联合解析函数，与这些选定的根逐个同芽。先选取适当阶的根变量导数，归纳其下一阶导数沿根的时间消失阶。简单根用隐函数定理。若零时间纤维消失，除去时间因子。其余情形选出解析中心 c(p)，代入 y=c(p)+t·z 后除去时间因子。所得方程沿新根的导数阶保持不变，零时间纤维却已恒为零，因此再除一次即可降阶。

[FamilyAt](../STLC3/FamilyAt.lean)、[SampleCurve](../STLC3/SampleCurve.lean)、[SampleSelection](../STLC3/SampleSelection.lean) 的 `sample_selection` 对多项式族应用上面的结果，选取统一幂换参及联合解析采样根。允许区间内的根趋于非零值或边界。

[TimeFactor](../STLC3/TimeFactor.lean)、[Regularize](../STLC3/Regularize.lean)、[Fibre](../STLC3/Fibre.lean)、[Selection](../STLC3/Selection.lean)、[SelectionLift](../STLC3/SelectionLift.lean)、[SelectionChart](../STLC3/SelectionChart.lean)、[ProjectAxis](../STLC3/ProjectAxis.lean)、[ParamSelection](../STLC3/ParamSelection.lean) 的 `Param.selects`。固定参数后，同时令正时间趋零、其余未知量趋于选定极限。先提取最大公共时间幂，在所有非零的约束上选同一条正则轴。沿此轴作 Weierstrass 预备，在剩余变量上投影。超滤子对每个选出的有限测试都保留非贫参数集上的纤维见证。对未知量维数归纳后，由采样根定理提升。整个过程保留所指定的极限点邻域。

[ParameterOrder](../STLC3/ParameterOrder.lean)、[OpenSelection](../STLC3/OpenSelection.lean) 的 `Param.unit_form_all`、`Param.select_open`。对于给定有限组解析量，在非贫子集上各量是零芽或时间整幂乘非消失联合解析芽。对能由局部有限解析符号判断的条件，若非贫参数集上的每个参数都有趋向给定极限的任意小正时间见证，则固定一次正整数幂换参后，能在所选参数的开邻域和统一的小正时间区间上给出联合解析见证。尚需把所用的极小化必要条件全部落实为这些测试，并处理多级价格的先后量词。这里没有假设一般的受限解析结构分胞腔定理。

## §11、§13 的驻值、空位置与核上非负的有限检验

[Pivot](../STLC3/Pivot.lean)、[PivotChoice](../STLC3/PivotChoice.lean)、[KernelTest](../STLC3/KernelTest.lean) 的 `Quadratic.finite` 证明，随参数解析变化的线性约束下，二次型在核上半正定可由局部有限解析符号判断。若某一约束非零，消去一个方向。所有约束恒零时，若存在正的对角值，则配方消元。沿测试滤子消元时用乘法清掉可能趋零的分母，允许秩降。

[DurationMask](../STLC3/DurationMask.lean)、[Slice](../STLC3/Slice.lean)、[CriticalTest](../STLC3/CriticalTest.lean)、[Nonnegative](../STLC3/Nonnegative.lean) 的 `Times.critical_test` 和 `marginal_test`。用乘以时长的对角映射表示双侧可变方向，利用联合端点导数的切片验证解析性。驻值和核上二阶条件可检验。极小词还满足所有位置的单侧一阶不等式，包括时长为零的位置。

[PlanShift](../STLC3/PlanShift.lean)、[PairInterior](../STLC3/PairInterior.lean)、[PairDesign](../STLC3/PairDesign.lean) 的 `Times.paired` 和 `Plan.Paired.extract`。以时长向量的导数恢复逐位置的拉回协向量配对。结合末端的严格违反、价格间距与短时条件即可恢复停下的子词及所有指定位置的配对估计。解析选择时只保留必要条件，无需假定选出的词仍实现极小值。

## §11、§13 的共同尺度解析族

[Trial](../STLC3/Trial.lean)、[TrialTest](../STLC3/TrialTest.lean)、[TrialSource](../STLC3/TrialSource.lean) 的 `Trial` 包含源点、总时长、价格、二阶必要条件、空位置单侧条件，以及每个实际价格小于容差乘末端违反量的估计。`Frame.Violation.trial` 先按要求的比值缩小违反容差，由真实轨道和最优性推出整个有限测试。

[Possible](../STLC3/Possible.lean)、[TrialLimit](../STLC3/TrialLimit.lean)、[TrialGerm](../STLC3/TrialGerm.lean) 的 `possible_of_gap`、`possible_origin`、`trial_germs`。固定两张表后，某个方向和字母对任意容差都有上述见证。各自的源点还属于原源集的状态投影。用有界法向量的紧性取得极限，对可由局部解析符号判断的源集作带参数解析选择。容差强制源点、时长、基础价格在零时间为零。

[PriceRoot](../STLC3/PriceRoot.lean)、[PositiveOrder](../STLC3/PositiveOrder.lean)、[PriceProfile](../STLC3/PriceProfile.lean) 的 `normalize`、`profile` 用带参数隐函数使基础价格精确等于同一正整数幂，保留所有时长的零芽或正阶正单位性质。

[SpreadProfile](../STLC3/SpreadProfile.lean)、[ProfileLower](../STLC3/ProfileLower.lean)、[ForcedProfile](../STLC3/ForcedProfile.lean) 的 `spread_profile`、`Profile.lower`、`Profile.design`。由 §2 定向、平衡、STLC 和整球失败推出一方向在独立乘子开集上的解析族，满足必要条件。可任取非空的正时长位置集并应用 §13 的余维七下界。对递归列表，同时得到停下子词及指定位置的配对。这里乘子彼此独立但共用一个时间幂，源集只取原点时无需另设两图间距。跨组尺度发散见下文。射线源与返回限制仍需进一步论证。

## §11 的多级价格和重复组

[TreeWidth](../STLC3/TreeWidth.lean)、[PriceGrid](../STLC3/PriceGrid.lean)、[AlignedStop](../STLC3/AlignedStop.lean) 的 `Aligned.stop` 只沿紧邻指定位置的实际子表下降。按字母表大小从小到大编号，大小 d+1 对应指标 d。每层的 `grid` 给各组单调编号。子表继承的编号与重新起算的编号只差常数。`Aligned.group` 在各组内固定本层编号和全部祖先编号，跨到下一组时本层编号恰好增加一。

[PlanShape](../STLC3/PlanShape.lean)、[Located](../STLC3/Located.lean) 的 `depth_test` 证明固定层级上存在可停节点可用时长的符号判断，`Located.of_shape` 还保留其前缀长度及具体字母表。

[DepthChoice](../STLC3/DepthChoice.lean)、[LayerPrice](../STLC3/LayerPrice.lean)、[PriceScale](../STLC3/PriceScale.lean)、[LayerLimit](../STLC3/LayerLimit.lean)、[LayerChoice](../STLC3/LayerChoice.lean)。在两表独立选择时可先固定方向再量化一切正乘子。给位置 r 的乘子取独立因子 θᵣ 乘各层 h 的整幂，指数为全表长减相应层编号。用 `Trial.change` 吸收共同缩放。非负指数使得零参数处仍可直接检验。先在各层取正整数倒数。若每层在固定更深层之后都不能任意趋零并停在该层，依次选取足够小的参数就会排除全部停点。`common_depth` 以此在非贫参数集固定层级及更深层参数，`abundant` 还固定违反字母。

[LayerFibre](../STLC3/LayerFibre.lean)、[LayerGerm](../STLC3/LayerGerm.lean)、[LayerFamily](../STLC3/LayerFamily.lean)、[LayerNode](../STLC3/LayerNode.lean)、[PriceParts](../STLC3/PriceParts.lean)、[GroupScale](../STLC3/GroupScale.lean)。`Hierarchy.family_origin`、`Family.node` 和 `Family.Node.design` 给出原点源下的多级价格解析族、固定节点及指定位置。`Node.uniform` 和 `Node.diverges` 给出组内共同尺度和相邻组尺度比趋无穷。当前层参数是时间正整数幂，祖先层参数可以解析依赖全部乘子。仍需处理这些额外导数。此处的结论只使用可检验的必要条件；论文命题中切口的返回限制和两张表的同时最优性并未由解析选择得出。

## §13 多级价格下的二阶下界

[FrozenScale](../STLC3/FrozenScale.lean)、[FlexHessian](../STLC3/FlexHessian.lean)、[PriceVariation](../STLC3/PriceVariation.lean)、[GroupLower](../STLC3/GroupLower.lean) 的 `Hierarchy.Family.Node.lower`。用各位置冻结系数的倒数独立改变同组的乘子。将基础价格和 D 个层参数的导数也限制为零，再利用 `projected_lower`，得余维至多 D+8 的下界，其中 D 为全字母表大小。这个常数与 B 和子表长度无关。此项比 §13 中余维七的结论弱，沿用“每隔一个取一个”的论证时，推论中二十个例外应相应核为至多 2(D+11) 个。这里仍需完成上界和例外计数。§12 在冻结版中是横穿方向，与 §13 的变分论证分开。

## §13、附录 N 的二次型上界

[PrefixForm](../STLC3/PrefixForm.lean)、[PrefixIdentity](../STLC3/PrefixIdentity.lean)、[PrefixPSD](../STLC3/PrefixPSD.lean) 的 `PrefixForm.identity` 从最后切点向前展开。记尾和为 S，d 为带帽累计费用的增量，v 为未带帽累计费用乘 k 的增量，Z 为末切点处的行向量，z 为该行向量的相邻差。二次型等于各项 (dₐ + Z vₐ) Sₐ² 之和减去 a < b 时各项 (z_b vₐ)(Sₐ−S_b)² 之和。由此给出整个矩阵半正定的定量充分条件。

[PrefixProducts](../STLC3/PrefixProducts.lean)、[PrefixBounds](../STLC3/PrefixBounds.lean)、[DiagonalUpper](../STLC3/DiagonalUpper.lean)、[EntryUpper](../STLC3/EntryUpper.lean)、[UpperForm](../STLC3/UpperForm.lean) 从增量、总时长和价格单调性证明上述判据。减去平方项后逐项估计剩余部分，误差随前缀系数上界线性增长，也允许位置时长为零。

[Hinge](../STLC3/Hinge.lean)、[PairFormula](../STLC3/PairFormula.lean)、[PairCharges](../STLC3/PairCharges.lean)、[PairBounds](../STLC3/PairBounds.lean)、[HingeUpper](../STLC3/HingeUpper.lean) 的 `Hinge.Pairs.from_charges`、`upper`。由前缀导数的三角关系、Hessian 对称性、驻值及其导数得到有序段对的混合二阶公式和标量上界。保留中间段贡献及其负号。这里的输入仍是抽象的端点一阶、二阶微分数据，需要从实际词的流核验三角关系、驻值导数、列增量及后续所选的几何变分。

## §13 真实有限词的上界

[WordSplit](../STLC3/WordSplit.lean)、[PushWord](../STLC3/PushWord.lean)、[WordChart](../STLC3/WordChart.lean)、[WordHinge](../STLC3/WordHinge.lean) 通过有符号流的逐段复合与局部逆，验证任意位置时长偏导等于将该位置向量场经后缀流推前的值。对不动后缀时长的参数方向再次求导得到三角公式，含对角。由此构造 `Times.Chart.Regular.data`，允许初始点带独立参数。微分过程中的终端法向量变化项由 `hessian_charge` 计算。

[Radial](../STLC3/Radial.lean)、[WordLine](../STLC3/WordLine.lean)、[WordStationary](../STLC3/WordStationary.lean)、[CutStep](../STLC3/CutStep.lean)、[ColumnBounds](../STLC3/ColumnBounds.lean)、[WordUpper](../STLC3/WordUpper.lean) 的 `Hierarchy.Family.Normalized.upper` 对以原点为源的多层解析族给出式 (upperH)，常数先于小参数、段对和系数选取。两种竖直线约定分别由 `vertical_normalized`、`image_normalized` 实现。后缀的相邻时间向量只差当前段，局部 Lipschitz 估计给出 k 的相邻差。恒零时长对应零速度，只对活跃位置微分价格等式。此处只需活跃段对满足几何共线条件。将对角项转成缩放后局部括号、选择相应系数以及移动源情形仍需证明。

## §13 例外计数

[ExcRank](../STLC3/ExcRank.lean)、[TimePairs](../STLC3/TimePairs.lean)、[ExcNorm](../STLC3/ExcNorm.lean)、[PairKernel](../STLC3/PairKernel.lean)、[ExcScale](../STLC3/ExcScale.lean)、[PairStrict](../STLC3/PairStrict.lean)、[PairSubset](../STLC3/PairSubset.lean)、[PairCount](../STLC3/PairCount.lean)。`Hierarchy.Family.Normalized.weak_count` 与 `strict_count` 是固定原点源的定量版本，使用本项目构造的多层价格。弱式至多二个例外，严格式至多 2(D+10) 个。固定原点省去移动源的一个分量。后式为任意给定下界 b 取得统一 δ > 0，满足 Σ 乘指定段时长小于 δ 时，在每个充分小的 s 上逐点计数。先限制终端水平导数及投到商空间的指定坐标，再利用带权时长导数估计和抽取隔项段对。常数随全字母表大小变化，独立于重复次数 B，后文使用固定二十的地方仍需复核。此结论尚不含移动源和几何系数的选择。

## §5–7 和附录 B 的射线比较

[RayChain](../STLC3/RayChain.lean)、[RayMarked](../STLC3/RayMarked.lean)、[ArcParameter](../STLC3/ArcParameter.lean)、[RayRapid](../STLC3/RayRapid.lean)。`System.Ray.rapid_of_tests` 在由有限解析符号判断的参数空间中，将半径、时间比和正质量的见证选成解析弧。`Rapid.marked` 把外半径化成整数幂，将半径的相对减少量换成参数差，给每个末步以质量幂下界。对有限链可达的内半径取下确界得到零，起点误差可任意小。正反向在同一弧上相遇时，`Marked.disjoint` 以共同参数化和 §4 的估计排除，允许两个方向的跳跃常数不同。尚需从具体测试验证这些有限符号和量级条件。

[Secant](../STLC3/Secant.lean)、[PuiseuxHeight](../STLC3/PuiseuxHeight.lean)、[HeightSecant](../STLC3/HeightSecant.lean)。`RayHeight.Puiseux` 要求在正侧取根后解析且原点值为零。`Expansion.secants` 给出包括内半径为零及两个半径相等在内的一致割线估计。对正的差芽，`Puiseux.relative` 给出外值乘相对半径差的正倍数下界，适用于任意小的相对间隔。

[Clock](../STLC3/Clock.lean)、[Density](../STLC3/Density.lean)、[WeightedDriver](../STLC3/WeightedDriver.lean)、[Motion](../STLC3/Motion.lean)。对由闭立方体中固定输入确定的场及任意连续非负系数，取和为时间密度。用单调广义逆构造可测控制，密度为零的区间不贡献积分。积分换元与短时解的唯一性给出 `Motion.actual`，在整个归一化区间上识别解析算子解与真实轨道。`Motion.route` 给出无跳跃、无误差的可拼接轨道及实际时间上界。解析性在连续系数的上确界范数和初值的乘积空间上成立。

## §5 的混合剖面与截段

[MixedResidual](../STLC3/MixedResidual.lean)、[MotionEquation](../STLC3/MotionEquation.lean)、[MotionDerivative](../STLC3/MotionDerivative.lean)、[MotionWeights](../STLC3/MotionWeights.lean)、[MotionShift](../STLC3/MotionShift.lean)、[MixedBounds](../STLC3/MixedBounds.lean)。`Average.mixed` 用解析差商同时控制系数与初值变化。慢场单独作用时在原点的轨迹恒零。快场项乘起点范数，即使范数在零点不可微，`shift_estimate` 仍给出整段位移的 Lipschitz 常数不超过 C|l|。`Motion.mixed_bounds` 对上确界有共同界的所有连续剖面统一证明式 (mixedbounds)，包括归一化速度、起点和中间点范数的可比性，以及非负时的真实时间和轨道。

[MotionRecover](../STLC3/MotionRecover.lean)、[MotionCut](../STLC3/MotionCut.lean)、[MotionReplay](../STLC3/MotionReplay.lean)。`cut_path`、`replay`、`cut_route` 对任意两个截点验证仿射换元，包括相等及倒序。反向时保留系数的原值，反向系统取相反符号的截段系数，此时倒序截段恢复非负性。

[ProfileLift](../STLC3/ProfileLift.lean)、[MotionProfile](../STLC3/MotionProfile.lean)、[ProfileSegment](../STLC3/ProfileSegment.lean)、[ProfileTest](../STLC3/ProfileTest.lean)。`Superposition.profile` 用截断的局部时间坐标及有限单位分解，将联合解析的实函数提升为取值于连续函数空间的解析参数族。`Motion.Profile.uniform_parts` 给出原文系数平方在紧集上的统一界。慢、快两组可用不相交的指标，在另一组补零。`atPoint_analytic` 和 `atPoint_eq` 证明中间点有联合解析延拓。`family` 接受独立非负快场因子，`capped_family` 引入一实数与起点范数相等的解析符号约束，恢复原系数 ρ²‖Q‖。两者均产生可与普通词和跳跃拼接的 `RouteFamily`，未使用高阶分类假设。

## §4 与附录中解析族的统一截断

[FreeDivision](../STLC3/FreeDivision.lean) 的 `Companion.divide_monic` 和 `divide`。在已有归一化除法中引入一个独立标量，分别代入零和固定小非零值再相减，得到任意实解析被除式的除法。关于最后一个变量的余式次数上界由除式决定。

[AnalyticGerm](../STLC3/AnalyticGerm.lean)、[DivisionIdeal](../STLC3/DivisionIdeal.lean)、[GermNoetherian](../STLC3/GermNoetherian.lean)。在 Mathlib 的邻域芽上取由实解析代表构成的子环。非零常数项保证可逆，故为局部环。对非零理想选取正则轴，将理想内余式的系数向量看作低一维芽环上的子模，有限生成后连同除式得到原理想的一组有限生成元。`AnalyticGerm.noetherian` 对任意有限维实赋范空间成立。

[Nakayama](../STLC3/Nakayama.lean)、[GermTail](../STLC3/GermTail.lean)。记逐次移去常数项并除以 t 的余式为 gᵢ，常数项为 aᵢ。用中山引理和 gᵢ = aᵢ + t gᵢ₊₁ 得到全部 gᵢ 在全部 aᵢ 生成的理想中。Noether 性给出某个 d，使 g_d 属于前 d 个系数生成的理想。`truncate` 给出带参数的实际等式 f(x,t) = ∑ᵢ aᵢ(x)(tⁱ + tᵈ bᵢ(x,t))。

[FiniteOrder](../STLC3/FiniteOrder.lean)、[JetNorm](../STLC3/JetNorm.lean)。第一个非零的 aᵢ 确定非零芽的阶。若所有系数为零则整芽为零。对系数单位球面用紧性，`uniform_truncation` 证明每个正测试半径下，所有系数共同受该半径内的一个函数值的绝对值乘常数控制。

[GermSplit](../STLC3/GermSplit.lean)、[GermNormalize](../STLC3/GermNormalize.lean)、[SliceDerivative](../STLC3/SliceDerivative.lean)、[SplitBounds](../STLC3/SplitBounds.lean)。沿变量维数归纳得到 `normalize`，即式 (coeffideal) 和 (norm) 所需的局部分解与系数上界，允许用不同的有限组解析系数。截到变量方向的迭代导数范数不超过全导数范数。`derivative_bound` 证明若 |k f(x,v)| 在给定球上至多 M，则缩小参数和变量邻域后，任意固定阶的变量导数至多 Cₙ M。缩小的范围先于 n 确定，k、M 可随参数变化。上述结论适用于联合解析族。涉及投影、量化和择优的受限解析集合仍需另行处理。

## 解析参数的量词处理

为处理 §4 以后反复出现的投影、极值和分数幂，以下模块在一般滤子上工作。使用时还需将论文的具体集合和函数逐一接入。

[AnalyticBase](../STLC3/AnalyticBase.lean)、[KnownTuple](../STLC3/KnownTuple.lean)、[AnalyticForm](../STLC3/AnalyticForm.lean)、[FormCalculus](../STLC3/FormCalculus.lean)。`Tame.Base` 表示在真滤子上对四则运算、正数开根和有限极限处的解析代入封闭、且每个元素符号最终确定的一族函数。`Form` 在趋零的额外变量上给出联合解析表示。

[FilterAtlas](../STLC3/FilterAtlas.lean)、[FilterScale](../STLC3/FilterScale.lean)、[ScaleField](../STLC3/ScaleField.lean)、[BaseLimit](../STLC3/BaseLimit.lean)。若所有坐标可共同细化，且每个解析式或最终为零、或为正单项式乘具有非零极限的解析式，`Scale.Normal.extension` 给出一个新的封闭函数族。

[PreparedAxis](../STLC3/PreparedAxis.lean)、[ShiftSeries](../STLC3/ShiftSeries.lean)、[AffineWindow](../STLC3/AffineWindow.lean)、[WindowDrop](../STLC3/WindowDrop.lean)、[Immediate](../STLC3/Immediate.lean)。当新变量与每个已有中心之差都与某个已有尺度可比时，`Immediate.extend` 将新变量加入函数族。证明用统一截断和 Weierstrass 预备化成首一多项式，再消去次高项、按与平移中心的距离缩放。非零极限点处的根重数严格下降，即使部分高次项在极限中消失也成立。对次数归纳即可处理同阶相消。

[PowerWeight](../STLC3/PowerWeight.lean)、[NewScale](../STLC3/NewScale.lean)、[ScaleSide](../STLC3/ScaleSide.lean)、[PowerAtlas](../STLC3/PowerAtlas.lean)。若正函数 t 乘任何已有正因子都趋于零或无穷，则任意两个不同有理幂的加权项严格分出量级。用分母 d 的正负两个方向各取一个小坐标，允许任一侧恒零。开根后选择同一侧的较大者，可将任意两组坐标共同细化。

[PowerTerm](../STLC3/PowerTerm.lean)、[PowerSum](../STLC3/PowerSum.lean)、[SingleScale](../STLC3/SingleScale.lean)、[TermDiff](../STLC3/TermDiff.lean)。`NewScale.sum` 在任意有限个不同幂次的非零项中选出唯一支配项，允许其余系数最终恒零。预备定理将单小变量情形归结到这样的和。

[PairDivision](../STLC3/PairDivision.lean)、[Conjugate](../STLC3/Conjugate.lean)。两个坐标 a、b 的乘积 w 已在原函数族中，设 y = a − b。以 S² − y S − w 除解析式 F(S,S−y)，得到 A(y)+a B(y)。当 A 与 a B 同阶时，A 与 b B 必不同阶，故 A−b B 最终非零。将 A²+yAB−wB² 除以它就恢复原式。`NewScale.extend` 由此给出第二类扩张，含同阶完全相消的情形。

[StrictCut](../STLC3/StrictCut.lean)、[PullBase](../STLC3/PullBase.lean)、[CutFilter](../STLC3/CutFilter.lean)、[ScalarChoice](../STLC3/ScalarChoice.lean)。对于与原函数族每个元素的严格大小关系都已确定的变量，`StrictCut.extend` 证明两种扩张穷尽。将一个实数存在量词压缩到有界区间。若某个已有函数在见证超滤子上与所选变量相等，直接代入。否则只保留有限个区间约束，在生成的滤子上扩张，再取区间中点。`FibreTest.choose` 保证有原函数族内的见证。

[VectorChoice](../STLC3/VectorChoice.lean)、[TameRel](../STLC3/TameRel.lean)、[TameAlgebra](../STLC3/TameAlgebra.lean)、[TameCompact](../STLC3/TameCompact.lean)、[TameExtrema](../STLC3/TameExtrema.lean)。`Rel` 与 `Func` 给出供正文受限实解析公式使用的语义。它们分别要求任意封闭参数族代入后最终决出真值、函数值仍在族中。`Rel.ex`、`Rel.univ`、`Rel.select` 处理任意有限维量化与沿滤子的选择。`Func.of_graph`、`Func.compact`、`analytic_germ`、`Rel.sup`、`Rel.inf` 处理由图像确定的函数、限制到紧集的解析映射、局部代表和上下确界。此处只用从具体公式到这些语义的方向。

## §4 参数引理

[SmallRadius](../STLC3/SmallRadius.lean)、[RadiusCoordinates](../STLC3/RadiusCoordinates.lean)、[RadiusPrepare](../STLC3/RadiusPrepare.lean)、[Ramified](../STLC3/Ramified.lean)。`Radius.near` 使用迭代滤子，先固定参数再令正半径趋零。每个固定正因子乘半径都趋零，故应用第二类扩张。负幂坐标必为零，正幂方向只需一个变量。得到 `Radius.prepare` 及 `Radius.ramified`，后者用 r = sᵈ 化为 sᵏ 乘非零解析因子，允许 k 为负整数。

[Laurent](../STLC3/Laurent.lean)、[FiniteOrders](../STLC3/FiniteOrders.lean)、[LaurentOrder](../STLC3/LaurentOrder.lean)。`Radius.uniform_list` 对全部参数以及有限函数族给出共同正整数分母和有限的首项分子集合，恒零芽单列。取任意参数超滤子作为系数族，再以有限覆盖归并。由 `Laurent.scaled`、`Laurent.unique` 识别唯一有理阶。`Laurent.puiseux` 接入射线高度定义。

[OpenBase](../STLC3/OpenBase.lean)、[RegularBase](../STLC3/RegularBase.lean)、[PositiveBase](../STLC3/PositiveBase.lean)。避开第一纲集的参数超滤子上，取所含开集生成的滤子和局部解析函数族。另在单个正参数趋零时使用 Laurent–Puiseux 芽。二者都有局部解析代表。`Regular.joint` 用选择定理取正的有效半径，在该半径连续的邻域内把逐参数等式升级为联合邻域等式。

[JointExpansion](../STLC3/JointExpansion.lean)、[CommonExpansion](../STLC3/CommonExpansion.lean)、[ParameterLemma](../STLC3/ParameterLemma.lean)。`Radius.parameters` 对任意非空开集取其内非空开球，`Radius.interval` 对一个正参数取共同区间。在其上，对有限个函数统一乘 rᵐ 并令 r = sᵈ，得到联合解析延拓。`Extends.series`、`Extends.coeff` 给出实际收敛幂级数及同一区域上所有系数的解析性。这是正文 Lemma (parameters) 对 `Tame.Func` 的版本。

## §§4–7 量化后的曲线选择与起点比较

[FibreBoundary](../STLC3/FibreBoundary.lean)、[SelectedArc](../STLC3/SelectedArc.lean)。`Rel.uniform_boundary` 给出实直线纤维的边界点数统一上界。压到有界区间后，边界点不能位于相对全部参数函数的严格分割内，再用超滤子有限覆盖。`Rel.arc` 将任意满足上述语义的关系沿正半径选成趋零的点，再统一开根获得实解析弧。

[TameReturn](../STLC3/TameReturn.lean)、[EndpointFront](../STLC3/EndpointFront.lean)、[FrontChoice](../STLC3/FrontChoice.lean)。`System.forbid_tame` 把能量下界与时间预算投影到有限维，禁止具有正补偿量的返回。`Ray.rapid_of_relation` 允许带量词的快步关系。`Sources` 要求在 C t 内真实可达，`Sources.front` 连接到 `Front`。后者也允许带跳跃且终点误差任意小的有限补偿链。若有正的可选质量下界，`Ray.no_positive_cost` 排除一族这样的返回。

[FrontComparison](../STLC3/FrontComparison.lean)、[FrontAppend](../STLC3/FrontAppend.lean)、[FrontWord](../STLC3/FrontWord.lean)、[SourceComparison](../STLC3/SourceComparison.lean)。`Front.compare` 在正反两个方向的端点族间排除正增益。将相反方向路径反向并用跳跃补足两端的差。有限个解析参数控制的路径可接在端点族之后。应用到所有时长独立非负的有界长度顶点词，`Front.separation` 给出对两套价目表一致的间隙估计，范围为起点权重零。正权重切口仍需射线估计。

## §§6、10–12 真实起点与重启

[SourceLists](../STLC3/SourceLists.lean)、[SourcePaths](../STLC3/SourcePaths.lean)。`Positions.forced_front` 允许随小预算变化的两侧紧起点集，时间阈值先于任意两个价目表。`System.paths_sources` 和 `paths_initial` 给出可直接用的一组，包括全部非负时长的有界长度顶点词，以及所有正向快轴的短段。反系统另取自己的起点集。

[PlanSlice](../STLC3/PlanSlice.lean)、[Restart](../STLC3/Restart.lean)、[NoContact](../STLC3/NoContact.lean)。`Plan.Slice.boundary`、`inside` 在接缝及一段中途切分。重启的后缀保留原来的价目表，前部位置时长清零。`Optimal.restart` 用同一信号的真实解比较，证明已付价格 Γ 不超过高度差 Δ 加水平罚项 b l，再加明确常数乘后缀时长乘 (l+|Δ|)。`raised` 允许高度增加后比较。`shortfall` 说明正时间到达某个起点投影时，高度差必须严格超过 λ 乘已用时间的一半。

[Protected](../STLC3/Protected.lean)、[AvoidOrigin](../STLC3/AvoidOrigin.lean)。`Front.protect` 对两侧所有前缀给出与相反方向起点的比较，`Protected.both` 得到两侧夹逼。`Protected.avoid` 排除了正时间触及双方共有起点投影，适用于共同半轴的每个点。`off_origin` 在起点集包含所有单段词、存在正时长位置时也处理初始时刻。这些结论的价格、时长条件在各声明中明列，尚需连接到完整参数选择和射线切口。

## §§5、7 与附录 B 射线快步

[HeightTame](../STLC3/HeightTame.lean)、[RayLift](../STLC3/RayLift.lean)、[MarkedFront](../STLC3/MarkedFront.lean)。`Puiseux.tame` 在整个小闭区间给出解析量化所需的代表，`secants_small` 对相对降幅 δ 一致地把高度变化控制到 εδ。`Ray.Marked.front` 重参数化后把整条有正补偿量的提升放入紧起点集，仍保留任意精度的路径结论。

[Travel](../STLC3/Travel.lean)、[TravelJoin](../STLC3/TravelJoin.lean)、[JumpMove](../STLC3/JumpMove.lean)、[OrdinaryMove](../STLC3/OrdinaryMove.lean)、[TravelPlans](../STLC3/TravelPlans.lean)。`Move.Valid` 要求时间预算内的关系可量化，存在实际补偿路径，位移随时间线性有界，初值变化引起的端点增量与初值增量之差至多常数乘时间乘初值改变量。证明跳跃、任意普通单段顶点流以及自由选择和有限次复合保持这些性质。`Includes.plan` 从任意合法计价词取得逐段表示。各段可用同一预算，故总预算常数依赖允许的段数。

[Outlet](../STLC3/Outlet.lean)、[OutletFollow](../STLC3/OutletFollow.lean)。`Outlet.sources`、`Outlet.tests` 允许在零半径先用真实起点，再进行任意固定上限的多段运动。零半径虚拟高度采用平移延拓，只在起始高度为零时断言它给出合法路径。附加解析剖面的具体运动界另见 §5 的 Motion 诸文件，尚待接到这一关系。

[TestStudy](../STLC3/TestStudy.lean)、[TestScale](../STLC3/TestScale.lean)、[TestChange](../STLC3/TestChange.lean)、[TestRoute](../STLC3/TestRoute.lean)。`System.Study.value` 是预算内正反两侧分别行动后增益的上确界，允许一侧为空。`value_flip` 交换两端、时间方向和高度符号。`Valid.func` 证明可量化，`Range.change_abs` 将扣除高度差后的增益变化控制到时间乘两端高度变化总量。严格正增益通过 `Range.route` 成为真实补偿路径，含跳跃和反向路径。两端半径皆零时由 `Range.no_zero` 排除小预算正增益。

[UpperTest](../STLC3/UpperTest.lean)、[RapidChoice](../STLC3/RapidChoice.lean)、[UpperMarked](../STLC3/UpperMarked.lean)。`Study.Upper`、`Lower` 用 δ = 1 − s 以及预算 εδ 表述 (rapid)。由上确界严格为正提取正下界 j，不需极值达到。`Upper.select` 同时选出半径、相对步长和 j。`Upper.rapid` 以初始预算常数乘 ε 再加高度增量绝对值除以 δ 作为新的相对预算，仍趋于零。联合开根后得 `Upper.marked`、`Lower.marked`，再由返回禁令得 `Upper.not_lower`。

[UpperOrder](../STLC3/UpperOrder.lean)、[UpperPrecision](../STLC3/UpperPrecision.lean)、[HeightInterval](../STLC3/HeightInterval.lean)、[SlowRadius](../STLC3/SlowRadius.lean)。`Upper.mono` 和 `Lower.mono` 证明上下类的序性质，`precision` 允许任意足够高阶变化。`interval_slow` 对避开两类的整个线段一致地控制正增益测试，半径严格为正且可比，半径相对变化至多为预算的常数倍。单一中性高度也适用。

[ReverseCone](../STLC3/ReverseCone.lean)、[HeightPower](../STLC3/HeightPower.lean)、[CorrectionTest](../STLC3/CorrectionTest.lean)。由正时间真实轨道的反射和解析恒等得到带符号的逆流，反转任意词得 `WordCone.opposite`。在正反两侧都包含充分长的普通词起点时，`bracket` 用水平修正词给出同一有理指数 β > 1 的上下类代表 ±r^β。

[GainRate](../STLC3/GainRate.lean)、[RateBound](../STLC3/RateBound.lean)、[RateOrder](../STLC3/RateOrder.lean)。`Neutral.dichotomy` 在两个方向都没有快步时，得到所有小测试非正，或正增益与时间之比的上确界具有固定有理阶 k。比较常数允许随外部时间上界变化。这里的阶来自先固定时间上界再令半径趋零的连续两次单侧极限。

[PowerCorner](../STLC3/PowerCorner.lean)、[UniformStep](../STLC3/UniformStep.lean)、[Accumulate](../STLC3/Accumulate.lean)、[RateChains](../STLC3/RateChains.lean)、[TinyRadius](../STLC3/TinyRadius.lean)。`Rel.power_corner` 把两次单侧邻域转为 0 < p ≤ ε^n 的统一域。`HasRate.steps` 在 [p,4p] 上选择共同的正时间下界。`Ray.accumulate` 有限次重复至时间和落入 [ε,2ε]。对任意正的有理 j > k，`HasRate.chains` 从 2p 起步留在环带，补偿量至少 εp^j，时间与补偿之和由常数乘 ε 加终末高度减初始高度控制。

[SmallMarked](../STLC3/SmallMarked.lean)、[SmallError](../STLC3/SmallError.lean)、[RateReturn](../STLC3/RateReturn.lean)、[RateExponent](../STLC3/RateExponent.lean)。`Ray.no_small` 允许误差不超过固定小常数乘总补偿量。`HasRate.no_close` 把上类去程、两次高度误差、环带内的链和下类回程接起来，排除双方误差均为 o(r^j) 且 j > max(k,0)。以水平修正给出的两条幂函数作上下界，得 `HasRate.ge_bracket` 的 k ≥ β > 1。

[OutwardFamily](../STLC3/OutwardFamily.lean)、[SecantShift](../STLC3/SecantShift.lean)、[NeutralRange](../STLC3/NeutralRange.lean)。`vary_upper` 把系数与预算同时趋零，选出半径下界 ε^n。`upper_higher`、`lower_higher` 保持两端同一系数，利用幂函数割线的上下界将所有正系数的分类提升到一个严格更大的有理指数。两边同时提升与 `no_close` 矛盾，得 `HasRate.interval`。

[ShiftGain](../STLC3/ShiftGain.lean)、[NeutralControl](../STLC3/NeutralControl.lean)、[NeutralRay](../STLC3/NeutralRay.lean)。`HasRate.control` 对整个非退化系数区间证明统一的正增益上界 CτR^k 及 |p−q| ≤ CτR。`Neutral.ray` 得到附录 B 最后一个引理，含高度 o(r) 和单高度或非退化区间两种选择。具体前提是原点平衡、取向、无幂球、两条幂函数上下界、给定测试的有效性及中性芽存在。中性芽存在性还需接触和闭环论证。

## §7 与附录 C 接触阶

[Margin](../STLC3/Margin.lean)、[MarginOrder](../STLC3/MarginOrder.lean)、[MarginShift](../STLC3/MarginShift.lean)、[MarginContact](../STLC3/MarginContact.lean)。将正增益除以相对半径差取上确界。`Upper.order` 给出预算固定时的非零有理阶，次数不随充分小的预算变化。`Upper.all_radii`、`at_fixed` 证明每个充分小外半径都有正测试。`Valid.shift_loss` 的比较常数及预算阈值先于扰动系数，故严格高阶的扰动保留分类，同阶的充分大有限系数可以离开上类。

[HeightCut](../STLC3/HeightCut.lean)、[ContactSequence](../STLC3/ContactSequence.lean)。在反证假设 `Divided` 下，`Span.refine` 取下类系数的上确界，在分界点两侧任意正幅度均有确定分类。分界系数若为零则 `Edge.improve` 与原增益阶矛盾。`Divided.sequence` 递推构造有限和 P i 及严格递增的有理幂次 k i，P (i+1) 比 P i 多非零项 c i · r^(k i)。对应的上下类代表 U i、D i 相差 2r^(k i)。这里尚未假定幂次无界。

[FibreList](../STLC3/FibreList.lean)、[LaurentGrid](../STLC3/LaurentGrid.lean)、[ContactGrid](../STLC3/ContactGrid.lean)、[ContactStrip](../STLC3/ContactStrip.lean)。`Rel.boundary_list` 以有限个可量化函数覆盖各一维纤维的全部边界点。`Bounded.miss` 表明若幂次有界，则任意分母格点总会漏掉一个首次出现的项。`OnGrid.lattice` 和 `separate_grid` 用它把边界点排除在一条固定带外，故 `Bounded.fixed` 给出带内判据的一致性。

[SecantLevels](../STLC3/SecantLevels.lean)、[UniformLimit](../STLC3/UniformLimit.lean)、[SlopeLimit](../STLC3/SlopeLimit.lean)、[SlopePower](../STLC3/SlopePower.lean)、[StripLinear](../STLC3/StripLinear.lean)。应用上一判据于与常数斜率的局部右比较。若两割线斜率分居给定常数两边，倾斜后的函数的区间极值给出判据相反的点。因此上下确界有同一极限。`Radius.convergence` 给出统一的正幂收敛率。`Bounded.linear` 得到带内任意两点共用的线性近似，误差至多 r^δ 乘高度差。该论证对 Lipschitz 函数直接成立。

[ContactSums](../STLC3/ContactSums.lean)、[GridExtension](../STLC3/GridExtension.lean)、[ContactLinear](../STLC3/ContactLinear.lean)、[FixedRatio](../STLC3/FixedRatio.lean)。将带内线性近似用于高度 Lipschitz 常数至多 1/4 的函数。若幂次有界，`fixed_ratio` 从指定指标以后选取格点所漏的首项。在第 i 项，任意权重 v i ≥ 1 与线性斜率之差均非零。这排除任意固定参数下高精度拟合整个加权尾和。

[ThresholdMap](../STLC3/ThresholdMap.lean)、[ThresholdFixed](../STLC3/ThresholdFixed.lean)、[PowerSecant](../STLC3/PowerSecant.lean)、[ContactSecant](../STLC3/ContactSecant.lean)、[SecantTail](../STLC3/SecantTail.lean)。将正增益测试转成归一化割线与隐式阈值的严格比较，证明阈值对高度的压缩估计。割线是带权和，权重在相对半径差为零时也有连续取值。若参数至其中心的距离至多 q^δ，则从第 l 项开始的割线变化比任何低于 k l + δ 的幂小。

[BoundarySpeed](../STLC3/BoundarySpeed.lean)、[TestEnvelope](../STLC3/TestEnvelope.lean)、[MovingLevel](../STLC3/MovingLevel.lean)、[ThresholdWindow](../STLC3/ThresholdWindow.lean)、[UnboundedContact](../STLC3/UnboundedContact.lean)、[NoRealization](../STLC3/NoRealization.lean)。`Rel.moving` 给出逼近极限参数的统一正幂速度。由上、下类测试控制阈值减割线的下确界。第一次固定参数比较限制可移动的窗口，在窗口内优化后第二次比较排除有界接触阶。`grows` 得到 k i 趋于无穷，`no_puiseux` 和 `no_known` 排除单个收敛芽以任意高的精度符合这些截断。

[LeadingJets](../STLC3/LeadingJets.lean)、[Specialize](../STLC3/Specialize.lean)、[StripSeparation](../STLC3/StripSeparation.lean)。`Radius.specialize` 在共同解析参数区间用导数恒等转移任意阶接触。对给定的二元可定义函数，取一个固定正参数的选择先于所有比较函数和精度。`separates` 得到一致有界的分离阶，`fixed_high` 将可定义判据固定在所有足够靠后的窄带上。

[RadiusModel](../STLC3/RadiusModel.lean)、[BandFilter](../STLC3/BandFilter.lean)、[BandPreparation](../STLC3/BandPreparation.lean)。以充分高的窄带、充分小的固定参数、随后充分小的正半径定义滤子。与基底中任意中心之差都等价于基底中的正尺度乘以固定符号。应用解析分解得到 `prepare_band`，在整个带上恒为零或等于正尺度乘以非零解析单位，单位的垂直输入是单个仿射坐标。

[FibreTuple](../STLC3/FibreTuple.lean)、[BandSeries](../STLC3/BandSeries.lean)、[BandLemma](../STLC3/BandLemma.lean)。`band_lemma` 允许任意满足带内条件的可定义中心。固定小参数后，代入 r = t^d 和 z = f(r) + r^N w，可同时展开有界参数和仿射坐标。非零情形有单一有理首阶，首系数与 w 无关，`BandSeries.leading` 的相对误差在 |w| ≤ 2 上一致趋零。`band_fixed` 适用于无参数函数。`band_floor` 为所有充分高的带提供同一整数下界阶。

## §7 与附录 C 奇异微分方程

[AnalyticContraction](../STLC3/AnalyticContraction.lean)、[SingularMean](../STLC3/SingularMean.lean)、[SingularSolution](../STLC3/SingularSolution.lean)。对连续函数空间上解析代入的积分算子，权重 d v^(dN−1) 的积分是 1/N。中心参数下的收缩使未知量方向的线性化可逆。`analytic_contraction` 和 `Singular.solve` 用实 Banach 空间的解析逆函数定理给出随半径解析变化的不动点。

[SingularEstimate](../STLC3/SingularEstimate.lean)、[SingularShadow](../STLC3/SingularShadow.lean)。对带残差的近似解，微积分基本定理的两侧不等式只在开区间使用导数。应用于乘以 v^(dN) 的差，以 1/N 吸收 Lipschitz 误差。`Singular.shadow` 得到同一个收敛芽，对所有近似解都保持其残差精度。

[PoleWindow](../STLC3/PoleWindow.lean)、[ScaledSlope](../STLC3/ScaledSlope.lean)、[RemoveSlope](../STLC3/RemoveSlope.lean)。中心可取一个足够高精度的近似解。换元 r = t^d 后得到至多有限负幂。高度 Lipschitz 界和中心残差保证归一化右端有界，故反复用 `Division.first` 消除全部极点，保留零半径处的高度 Lipschitz 常数。

[NormalizedError](../STLC3/NormalizedError.lean)、[RecoverSlope](../STLC3/RecoverSlope.lean)、[TruncationMatch](../STLC3/TruncationMatch.lean)、[RegODE](../STLC3/RegODE.lean)。`Residual.accurate` 验证换元前后的导数和残差恒等式，`Singular.recover` 还原到原半径。`regODE` 对给定接触序列和固定的可定义斜率函数，只需在某一条窄带上满足 C/r 的 Lipschitz 界，就排除任意精度的拟合与微分残差同时成立。使用处还要从路径比较构造该斜率及近似解。

## §§7–8 比较与共同斜率

[BudgetMove](../STLC3/BudgetMove.lean)、[BandWitness](../STLC3/BandWitness.lean)、[OnBand](../STLC3/OnBand.lean)、[ZeroLoops](../STLC3/ZeroLoops.lean)。`Upper.compare_both` 同时允许从上下类端点接上两组可验证的路径，预算按固定测试选择。`band_witness` 证明存在正的可定义见证时可在整条窄带上要求统一的幂次下界。分别取正增益、与端点集的距离作见证，得 `band_no_gain` 和 `NearLoop.exact`。后一条还需要近闭环存在与纤维闭性，可保留穿过反向半截面等条件。

[LoopStep](../STLC3/LoopStep.lean)、[LoopSlope](../STLC3/LoopSlope.lean)、[BandSupport](../STLC3/BandSupport.lean)、[SlopeBound](../STLC3/SlopeBound.lean)。`Support` 对应 (looptaylor)，在初始半径、初始高度、水平位移三者同时变化时要求存在真正满足路径关系的端点。`Support.compare` 拼接两次相反位移，给出 `unique` 和高度比较。斜率取所有允许常数和正半径的斜率集合之上确界，在适用处该集合为单点。给定在任意高阶 U i 上的 `Variations`，取 Taylor 常数为辅助参数的倒数，得到固定预算的一致界。再用一次正见证估计得到统一变化半径，将带宽直接缩至此半径以下，得到 `Variations.lip`。

[RayTaylor](../STLC3/RayTaylor.lean)、[RayDifference](../STLC3/RayDifference.lean)、[LoopObstruction](../STLC3/LoopObstruction.lean)。取两侧增量 ±r^j，幂函数割线在相对增量零处可微，因而上截断的二阶误差至多 r^(2j−1)。预算趋零时另以 `Variations.budgets` 得到 r^n 变化半径和 r^(−n) 的常数界。取 j=n+k+2 后，`Variations.approx` 对同一斜率构造任意 k 的导数残差。结合 `regODE` 得 `no_variations`，尚需由第 7 节的路径几何产生闭环并证明所需的三变量变化。

## §8 与附录 G 闭环变化

[SegmentMap](../STLC3/SegmentMap.lean)、[SplitLoop](../STLC3/SplitLoop.lean)、[LoopScale](../STLC3/LoopScale.lean)。`SplitLoop` 要求在 r=s^d 下解析的两段路径、反向半截面上的分点、原点处横截的一个时长方向，以及所有小预算下的真实变化。用解析分解替代沿弧的逐项二阶微分。第一段位移首阶 k 满足 0<k≤d。以 s^k 为单位同时缩放初值和快场时间增量，并把第一段的 s 改成 s(1+λ)^(1/k)。`SplitLoop.normalize` 给出解析延拓，其零参数截面精确等于两列的线性组合。

[OpenBand](../STLC3/OpenBand.lean)、[LoopColumn](../STLC3/LoopColumn.lean)、[LoopInverse](../STLC3/LoopInverse.lean)、[LoopHeight](../STLC3/LoopHeight.lean)。`protect` 在 U i 的开邻域同时给出非负终端惩罚。向两侧取差商排除首列完全竖直，反向半截面保证其投影平行于射线。快场的投影横截，故 `Normalized.solve` 可在极限参数处一起解析反解水平目标，零变化对应原闭环。

[LoopTaylor](../STLC3/LoopTaylor.lean)、[LoopVariation](../STLC3/LoopVariation.lean)。对高度增量作带参数的解析分解，用线性因子局部 Lipschitz 性得二阶余项。无增益条件消去初值方向的线性项。`SplitLoop.support` 用 r≤s^k 换回原变量，得到 (looptaylor) 的 C/r 界。`ContactSequence.no_split` 排除在所有充分高阶 U i 上存在上述解析闭环。此前仍须由测试路径导出带指定穿越的近闭环。

## §8 与附录 G 从近闭环到解析闭环

[TameNeighborhood](../STLC3/TameNeighborhood.lean)、[Pack](../STLC3/Pack.lean)、[MarkedPiece](../STLC3/MarkedPiece.lean)、[SelectedPack](../STLC3/SelectedPack.lean)、[ActiveDuration](../STLC3/ActiveDuration.lean)。有限维紧参数集上的解析映射可在整片邻域内换成可定义函数。三个路径包之间插入一个指定顶点流。保持预算严格为正时，持续时间可向两侧变化。

[BandCost](../STLC3/BandCost.lean)、[CostSelection](../STLC3/CostSelection.lean)、[MarkedCost](../STLC3/MarkedCost.lean)。用紧集上的最小代价同时控制穿越位置、回到起点的误差和指定时长相对 r² 的缺口。若代价任意高阶小，带上的幂下界迫使整个带内有零代价解。选择预算随半径一同趋零的解，用实 Puiseux 参数化得到解析族。

[SelectedLoop](../STLC3/SelectedLoop.lean)、[CrossingGap](../STLC3/CrossingGap.lean)。上述族满足 `SplitLoop`，故 `Pack.crossing_gap` 给出所有快场和参数的统一代价下界。第 7 节由两条检验路径构造满足此精度的近闭环仍待证明。

## §5 与附录 D 截面及直接间隙

[BandFront](../STLC3/BandFront.lean)、[DirectGap](../STLC3/DirectGap.lean)。固定来源族的补偿路径在带上不能有严格增益。把带中心向两侧平移 r^d，得到 (directgap) 两侧的严格余量，量词依次为充分晚的截断、充分小的预算、充分小的半径。

[RaySection](../STLC3/RaySection.lean)、[GenericForms](../STLC3/GenericForms.lean)、[GenericSection](../STLC3/GenericSection.lean)。写截面为 x₀−ay=0、水平射线为 (a,1)。对全部顶点与有序顶点对同时选择正则方向，证明 `Cut.generic_exists` 保留快场横截性、楔积与 Lie 行列式的非零芽。

## 附录 D 双场比较

[Transit](../STLC3/Transit.lean)、[TransitLaw](../STLC3/TransitLaw.lean)。快场轨道从任意小初值出发以横截位移参数化。解析隐函数给出与原时间的局部双向逆。由符号、群律和微分方程可检查哪些位移由原闭立方体控制正向实现。

[TimeTaylor](../STLC3/TimeTaylor.lean)、[Stroke](../STLC3/Stroke.lean)、[StrokePair](../STLC3/StrokePair.lean)、[TransversePair](../STLC3/TransversePair.lean)。记 V 和 W 为横向速度 +1、−1 的场。两种次序都回到截面。位移写成 t g(q,t)，g(q,0)=A(q)，A=V+W。两种次序分别有 2∂ₜg=DA A±[V,W]，括号约定为 DW V−DV W。用 `Move.ordinary_valid` 和正时长把两种次序接回同一可比较路径族。

[RayShape](../STLC3/RayShape.lean)、[RaySecant](../STLC3/RaySecant.lean)、[RelativePlot](../STLC3/RelativePlot.lean)。令 r=s^d，解析化相对变化 f(r(1+u))=r G(s,u)。对两端点的割线因子对称化，得到解析割线斜率，沿 (0,c,−c) 的导数为零。

[PairProbe](../STLC3/PairProbe.lean)、[ProbeDerivative](../STLC3/ProbeDerivative.lean)、[ProbeHeight](../STLC3/ProbeHeight.lean)、[ProbeCompare](../STLC3/ProbeCompare.lean)。取 t=rv，初始半径移动 −t Y(A)/2。与 (paircomm) 等价的中心差分在同一个解析邻域内计算。原始终点高度减 f(终点半径) 等于 rv 乘 `effect`。其 v=0 时的值是 R=(Z−f′Y)A，v 导数的两倍为 r(R (Z−f′Y)DA e_z ± (Z−f′Y)[V,W])。曲率项由割线的对称性消去，省去对截断残差求导。半径均在 (0,2r) 内，用上、下标记弧间的实路径比较控制误差。

[ProbeBound](../STLC3/ProbeBound.lean)、[PairRemainder](../STLC3/PairRemainder.lean)、[PairEither](../STLC3/PairEither.lean)。在第 k 阶比较中取 v=r^(k+2)，高度间隙小于 r^(3k+7) 即足够。若 R 没有一致正幂下界，两种次序给出同一批截断和半径上的 R 与括号残差同时任意高阶小。

[AnalyticFloor](../STLC3/AnalyticFloor.lean)、[ScaleForms](../STLC3/ScaleForms.lean)、[UnitGeometry](../STLC3/UnitGeometry.lean)、[FlatDet](../STLC3/FlatDet.lean)。若非零解析芽在带上恒零，在靠近零的开集上也恒零，违反解析唯一性。非零芽因此有幂下界。场乘以非零因子 b,c 后，行列式与子式平方和分别乘 (bc)²。横截速度 ±1 的情形行列式就是截面上 A 与括号的有向面积。两个残差同时任意高阶小迫使行列式在完整邻域内恒零。

[SharedAxis](../STLC3/SharedAxis.lean)、[TransitPush](../STLC3/TransitPush.lean)、[TransitTransport](../STLC3/TransitTransport.lean)。用横截坐标下的空间轨道芽相等定义共轴。两场之和在第一条轴上恒零会使它们共轴。沿第一场流把场值运回初始点，推前它对时间的导数得到原 Lie 括号。证明使用局部逆流与混合二阶导数对称性。

[FixedDirection](../STLC3/FixedDirection.lean)、[ParallelField](../STLC3/ParallelField.lean)、[AnalyticSlope](../STLC3/AnalyticSlope.lean)、[ParallelFloor](../STLC3/ParallelFloor.lean)、[PairGap](../STLC3/PairGap.lean)。Wronskian 恒零推出共线，跨零点用解析唯一性延拓。异轴时选一个固定时间得到原点非零的共线场。其残差由 `regODE` 或非零竖直分量给出下界，再由子式下界传给 A。`Cut.pair_gap` 得到 (pairgap) 在后续所用所有充分晚 U n 上的严格下界，全部有序对共享一个指数。此处未把结论扩展至任意同精度 Puiseux 近似。

### 附录 E 的相对步长下界

[UniformOffset](../STLC3/UniformOffset.lean)、[OffsetCost](../STLC3/OffsetCost.lean)、[TwoLetter](../STLC3/TwoLetter.lean)、[MixBound](../STLC3/MixBound.lean)。对所有小偏移同时作一阶展开，余项乘半径后至多为偏移平方。用两个非负时长的实际顶点流逼近两场的凸组合。对横截方向施加任意小的固定罚率，沿 U n 取时间 r^(k+2)，可把一阶比较余差压到 r^k。

[MixedSupport](../STLC3/MixedSupport.lean)、[FastMargin](../STLC3/FastMargin.lean)、[VertexSlope](../STLC3/VertexSlope.lean)、[StepSupport](../STLC3/StepSupport.lean)。由全部两场比较构造同一个横截斜率。用 (pairgap) 调整它，使所有快场都能承受 ±γ r^d 的径向斜率扰动。慢场在原点消失，扰动损失至多 C r^(d+1)。所得两个线性泛函在所有允许的正增量上均非负。

[TraceRegion](../STLC3/TraceRegion.lean)、[StepSecant](../STLC3/StepSecant.lean)、[ChordTest](../STLC3/ChordTest.lean)、[Step](../STLC3/Step.lean)。对速度的积分使用首次到达估计，无需带跳跃路径连续。由顶点界推到闭立方体，积分得 `Guard.on_route`。当 Δ≤r^(d+2) 时，整条测试轨道距上图的外端至多 r^(d+1)，两种割线与上图斜率之差都至多 γ r^d/2。按步长方向选径向斜率的符号，得到与该积分界相反的严格不等式。`Cut.step` 对充分晚的 n、充分小的 r 及所有小参数同时排除了两个方向的这种短步长。这样可在证明步长界时省去一般变分引理，重叠投影问题仍需另证。

### 附录 E 路径精度和重叠的前半部分

[ZeroRadius](../STLC3/ZeroRadius.lean)、[Zoom](../STLC3/Zoom.lean)、[TestArc](../STLC3/TestArc.lean)、[FreeOutlet](../STLC3/FreeOutlet.lean)。在截断足够晚时排除任一方向的零内半径。由严格增益选出以外半径为参数的可定义弧，时间等于趋零的系数乘相对步长。见证包括实际出口点和预算。趋零的正参数可用可定义右逆重参数化。

[Corridor](../STLC3/Corridor.lean)、[Exchange](../STLC3/Exchange.lean)、[PathJump](../STLC3/PathJump.lean)、[AvoidZero](../STLC3/AvoidZero.lean)。把两侧可比较性、初值稳定性和直接间隙放在共同预算内。若点距上下两族端点分别至多 ε，交换前后段给出任意两点的高度差界、截面高度界、状态界和跳跃大小界。从正射线附近出发或结束的子路径承袭相对原点的幂次距离下界。

[IntervalWitness](../STLC3/IntervalWitness.lean)、[Foot](../STLC3/Foot.lean)、[AxisOrder](../STLC3/AxisOrder.lean)、[ProjectedVelocity](../STLC3/ProjectedVelocity.lean)。对紧参数解析族，长度 ≥u 的区间上的 u^k 小量控制固定区间上的 u 小量。沿第一快场投回截面，异轴使第二条轴有非零首项。适当选取截面纵坐标 y+θz 并交换两场次序，便得到正向趋零的投影参数。计算此投影下的速度和图上法向残差。

[SmallDerivative](../STLC3/SmallDerivative.lean)、[FootEstimate](../STLC3/FootEstimate.lean)、[SpreadError](../STLC3/SpreadError.lean)、[ReturnAxis](../STLC3/ReturnAxis.lean)、[AxisApprox](../STLC3/AxisApprox.lean)。由区间上的残差小量推出轴投影沿整段的高度误差估计。若区间长度有固定的幂下界，`Transit.axis_approx` 给出从零出发两个顶点流的端点逼近，覆盖固定相对宽度的横向区间。这里允许原系统或反向系统。所需误差阶先于具体 Puiseux 图选定。仍需从重叠的轨道段推出所需的残差界。

### 从两段轨道的重叠到相切

[AffineError](../STLC3/AffineError.lean)、[TransitChart](../STLC3/TransitChart.lean)、[StripDerivative](../STLC3/StripDerivative.lean)。对任意 f=o(y) 的 Puiseux 图以相对偏移解析化，得到二阶余项乘 y 至多为偏移平方。沿两场分别取截面脚点作为局部坐标。第二场横向位移 y^(n+4) 后投回第一截面，若高度差至多 y^(2n+5)，则法向速度残差至多 y^n。

[ChartHeight](../STLC3/ChartHeight.lean)、[ThinContact](../STLC3/ThinContact.lean)、[MatchFlow](../STLC3/MatchFlow.lean)。在同一纵坐标、横坐标下，沿截面高度参数的差商在原点的竖直分量为一。因此两点满足交换界且比较系数足够小，就能将全状态差和脚点高度差控制在误差的固定倍内。初值连续依赖把第二场起点配对传到终点，再用第一场配对得到上述回投误差。

[TileBound](../STLC3/TileBound.lean)、[NoOverlap](../STLC3/NoOverlap.lean)。针对附录 F 所需的窄弧和宽弧，定义共同覆盖的横向区间，要求长度有幂下界、纵向参数可取遍一个固定相对邻域、区间与半径之比可任意缩小。若两弧在区间上离原系统和反向系统的两段流端点均有幂下界，`Transit.no_overlap` 给出矛盾。倾斜坐标和比较斜率先于两个下界指数选取，此后选误差阶，最后才量化具体的两张图和时间预算。此结论针对上述共同覆盖条件，未声明附录 E 中更一般的重叠引理。

### 从实际顶点段得到覆盖和距离条件

[TwoGap](../STLC3/TwoGap.lean)、[Through](../STLC3/Through.lean)。先走原系统或反向系统的任意两个顶点流，再接可比较的路径族，仍有统一直接间隙。保留一点的前段、后段和反向延拓，得 `Corridor.remote_power`。若两端半径均不小于 r^n，则该点离上述两段流端点至少 r^(nk+1)，其中 k 是直接间隙的指数，前后延拓误差至多 r^(nk+1)。

[PowerWindow](../STLC3/PowerWindow.lean)、[ProjectInterval](../STLC3/ProjectInterval.lean)。窄弧使用横向尺度 y^β，1<β<l。宽弧用 β=1，极限开区间的闭包含零。仅要求在每个固定内部子区间上最终覆盖，由幂函数在一处的连续性给出相对邻域，满足 `Overlap` 中的全部量词。

[RayScale](../STLC3/RayScale.lean)、[Sweep](../STLC3/Sweep.lean)。改变半径参数且商趋于一时，允许损失一阶，覆盖与距离结论同时传递。由沿截面的脚点以倾斜纵坐标参数化，得到平坦的 Puiseux 图。对所有异号顶点对统一选取系数，得到 `Cut.no_sweep`，其精度可任意提高。

[RayTangent](../STLC3/RayTangent.lean)、[FastSegment](../STLC3/FastSegment.lean)、[LegCover](../STLC3/LegCover.lean)。若实际顶点段有一个端点与水平射线一阶相切，沿场投回截面仍然一阶相切。从两个端点投影所得脚点相同。利用实际流的连续性与归一化流的局部逆，在两端横向坐标之间每一点都得到同一条实际轨迹上的覆盖。

### 附录 F 的有限序列和相交

[ScaleOrder](../STLC3/ScaleOrder.lean)、[FastTravel](../STLC3/FastTravel.lean)、[ScaleDistance](../STLC3/ScaleDistance.lean)、[SmallTravel](../STLC3/SmallTravel.lean)。在有限个可定义标量和半径净变化中选共同首阶。快段的横向位移控制全段，零时长也适用。相对于当前半径和弧段净变化都可忽略的慢段不会改变首阶横坐标。遍历顺序可取原序或逆序。

[OppositeSweep](../STLC3/OppositeSweep.lean)、[NarrowChain](../STLC3/NarrowChain.lean)、[WideEdge](../STLC3/WideEdge.lean)。若所有节点横坐标均为半径的小量，按共同首阶归一化。任一非零横向极限使首尾均为零的有限序列在同侧产生两个反向快段的重叠，已被排除。若横向极限全部为零，则净半径变化的首项也为零，矛盾。由此得到 `Course.not_narrow`、`Course.first_wide` 和 `Departure.not_arrival`。此处要求弧段净变化有幂下界且慢段量相对它趋于零，稍后需从两条严格测试路径中选出这样的弧。

[SquareRoot](../STLC3/SquareRoot.lean)、[Rectangle](../STLC3/Rectangle.lean)。对两条矩形路径的坐标差作复数编码。若无交点，平方映射的路径和同伦提升给出整个参数正方形上的连续平方根。沿两条相邻边实部不能变号，沿另两条边虚部不能变号，故两个对角顶点处原坐标差的虚部同号，与端点次序反转矛盾。

[SlitAngle](../STLC3/SlitAngle.lean)、[SlitCrossing](../STLC3/SlitCrossing.lean)、[Excursion](../STLC3/Excursion.lean)。用 |x|+|y| 作为半径，在正射线两侧选取角坐标 −2 和 2。证明连续性与坐标恢复。用矩形相交和介值定理直接取得实际投影交点，并在第二条弧的前段或第一条弧的后段找到负半射线上的点，无须另用 Jordan 曲线定理。

[KnownCurve](../STLC3/KnownCurve.lean)、[FirstLevel](../STLC3/FirstLevel.lean)、[ChainTimes](../STLC3/ChainTimes.lean)。把弧的参数、自由运行时刻一并纳入可定义选择。截在纵坐标第一次降至起点半径一半之处，若未到达则保留整弧。有限节点取各段端点夹到截取的区间中，可沿任一方向取样。

[Pieces](../STLC3/Pieces.lean)、[Panel](../STLC3/Panel.lean)、[InitialChain](../STLC3/InitialChain.lean)、[PanelSide](../STLC3/PanelSide.lean)。慢段保留相对误差和绝对误差，快段保留整条正向流。若截后所有节点相对起点半径的横向极限都是零，则末节点相对纵坐标趋于一，不会在半径一半处被截去，从而归入完整窄弧的矛盾。由第一个宽节点得到实际弧在正纵坐标半平面中的出发侧或到达侧，并取得排斥反向同侧的快段证据。

### 在两条测试路径上选弧

[VisitGap](../STLC3/VisitGap.lean)、[SlotChange](../STLC3/SlotChange.lean)、[Track](../STLC3/Track.lean)。用纵坐标与原测试外半径的较小者累计变化。每一段若碰到射线，取首次和末次接触，前段最后接触到本段首次接触之间或者没有间隔，或者是一次离开射线再返回的弧。快段两次接触的耗时为零，慢段从较小半径处估计。用段数归纳可从总变化 G 取得净变化至少 G/(2N+1) 的弧。此论证允许射线上的接触时刻集有无限多个分支。再以可定义选择同时固定弧的两端。

[RescaleGap](../STLC3/RescaleGap.lean)、[VisitRadius](../STLC3/VisitRadius.lean)。以任意一个端点的半径 y 为新参数，设 H 为该弧的半径净变化绝对值，原半径为 r。由 y≤r+H 以及 H≥cG、G≥r^D，分 y≤2r 和 y≥2r 两种情形得 H≥y^(D+2)。慢段对半径的相对误差乘 y 后仍为 H 的小量。

[TrackSide](../STLC3/TrackSide.lean)、[TrackCross](../STLC3/TrackCross.lean)。在两个方向上分开取样。两弧若有相同覆盖与距离条件，出发、到达两侧分别一致且相反。以较大端点半径再次参数化，得到投影相交点及拼接路径上的负半射线点。此时交点只要求平面投影相等。将这些条件用于严格测试还需构造路径和校验比较误差。

### 从拼接弧到第 8 节的定量矛盾

[PackStable](../STLC3/PackStable.lean)、[LongLeg](../STLC3/LongLeg.lean)。紧参数集上的解析端点映射在零预算时局部恒等，故统一小时间的初值 Lipschitz 常数可以取 2。重放允许绝对误差，并给出串接误差的上界。对任意子区间，若没有实际时长至少 y² 的横向顶点段，从 O(y) 的初态出发，位移为 o(y)。这里 y 为两弧较大端点的公共半径。

[MarkedJoin](../STLC3/MarkedJoin.lean)、[JoinMarker](../STLC3/JoinMarker.lean)。因为路径在负半射线点已经走过至少一个半径的纵坐标差，必可在此前找到一段足够长的横向顶点流。分别处理标记段、交点和负半射线点的三种先后次序，给出标记段前、段后到负半射线、最后回到正射线三段的重放参数。

[ReplayRadius](../STLC3/ReplayRadius.lean)、[ReplayJoin](../STLC3/ReplayJoin.lean)。把初态改到上高度图上，经过三次重放和一次保留的顶点流。若输入误差、交点误差、端点误差和各段重放误差均至多 η，则负半射线点的全状态误差至多 33η，回到上高度图指定点的误差至多 72η。由此构造第 8 节 `Pack.cost` 的实际参数见证。

[Agreement](../STLC3/Agreement.lean)、[CoveredTrack](../STLC3/CoveredTrack.lean)、[CloseTracks](../STLC3/CloseTracks.lean)、[NoTracks](../STLC3/NoTracks.lean)。把射线访问点处的误差 y^(n+2) 变为交点和端点的误差 y^(n+1)，沿两弧较大半径的公共参数得到代价至多 y^n。用 `Pack.crossing_gap` 和 `Cut.no_sweep` 排除两条满足 `Track` 和 `Covered` 的路径同时存在。`Cut.no_tracks` 中误差阶先于高度图指标、预算、路径及其分段选定。仍需从具体严格测试给出相应路径。

### 还原严格测试的路径和量词

[PackPower](../STLC3/PackPower.lean)、[Slices](../STLC3/Slices.lean)、[Trip](../STLC3/Trip.lean)。固定段数 N 后选一个有限维紧参数族重放任意截出的子词，误差至多逐段误差的 3^N 倍。比较时保留正反向截段和真实跳跃，重放时才删除跳跃。两端同在上图或同在下图均可，利用图间距给出每一处的两向延拓。

[TripScale](../STLC3/TripScale.lean)、[TripOrder](../STLC3/TripOrder.lean)、[TripCover](../STLC3/TripCover.lean)。由避零界先从外半径 r 得到所有访问半径 y≥r^(d+2)，再交换参考点得到 r≥y^(d+2)。若源点间隙指数为 d、两段端点间隙指数为 k，则距离指数可固定为 (d+2)((d+2)k+1)。`tripOrder` 同时覆盖原始步长、两次换参数、跳跃大小和重放误差的精度损失。

[Itinerary](../STLC3/Itinerary.lean)、[RawTest](../STLC3/RawTest.lean)、[NoRawTest](../STLC3/NoRawTest.lean)。每一条路径在比较前只分为慢段、快段和锥内跳跃。最后一类由交换界归到慢段的绝对误差内。先选共同斜率、距离指数和精度，再取充分靠后的高度指标，最后取两条路径都适用的预算和半径。两条方向相反的严格测试不能同时存在。

[SegmentShift](../STLC3/SegmentShift.lean)、[JoinSegments](../STLC3/JoinSegments.lean)、[JumpPath](../STLC3/JumpPath.lean)、[MovePlay](../STLC3/MovePlay.lean)。验证拼接、平移、计时上界放宽、反序拼接和有限词的可定义中间点选择。正向的锥内直线用于最后一次跳跃，时钟无需支付其长度。

[PlayStudy](../STLC3/PlayStudy.lean)、[TestBounds](../STLC3/TestBounds.lean)。由两端实际严格测试和末次增量构造原顺序路径。应用步长引理和零半径排除，再结合上面的矛盾，证明 `PlayStudy.neutral` 和 `PlayStudy.ray`。这里 `PlayStudy` 要求两端运动有有限分段和比较族，仅涉及具体片段及其子区间，并未假定存在中性函数、相交或返回。定理另需定向、横截方向、无公共轴、上下夹逼和幂球失败假设。

### §5 至 §8 的普通片段、源点和射线比较

[Kit](../STLC3/Kit.lean)、[Playable](../STLC3/Playable.lean)、[JumpKit](../STLC3/JumpKit.lean)。把两个方向的局部运动和原时间方向的紧解析重放族合在一起。证明每个片段可插入零时长的恒等运动，因此各自可实现的片段可以使用同一个比较族。验证有限选择、串联和任意固定次数的迭代。

[VertexKit](../STLC3/VertexKit.lean)、[VertexArc](../STLC3/VertexArc.lean)、[VertexPiece](../STLC3/VertexPiece.lean)、[OrdinaryPlay](../STLC3/OrdinaryPlay.lean)。横截方向上的全部顶点包括零速度顶点，可任选正向或逆向。对每一顶点从端点选出可定义时间，证明所选轨迹上的每个子区间有可重放的正反向实现。

[SourceMenu](../STLC3/SourceMenu.lean)、[LocalMenu](../STLC3/LocalMenu.lean)、[RayTests](../STLC3/RayTests.lean)。允许在半径零加入满足 Sources 的源点族，以及保证上下夹逼的有限词。`ray_menus` 同时允许两端任意固定次数的组合。`ray_ordinary` 已对原顶点与锥内跳跃消去实现条件，保留无公共轴、定向、横截和幂球失败等几何条件。比较结论为 `Study.RayBound` 的单障碍或共同受控高度区间。

### §5 的解析混合片段及其反向截取

[Device](../STLC3/Device.lean)、[DeviceBound](../STLC3/DeviceBound.lean)、[DeviceModel](../STLC3/DeviceModel.lean)、[DeviceReplay](../STLC3/DeviceReplay.lean)。对紧集上解析的固定项和随起点范数缩放的非负系数，证明实际路线、位移、统一 Lipschitz 余项、局部可定义代表、参数选择和重放族。固定项无需在快场上为零，因此同样可用来重放。

[Formula](../STLC3/Formula.lean)、[FreeDevice](../STLC3/FreeDevice.lean)、[ProfileCurve](../STLC3/ProfileCurve.lean)。对公式 (profiles) 保留每个平方项和 ρ²‖Q‖，截取时把两个截点都作为参数。重放的 ρ²‖Q‖ 直接取自原起点，反向时也不重新施加截点处的上界。点值模型统一覆盖整个闭时间区间。

[ProfilePortion](../STLC3/ProfilePortion.lean)、[SlowRun](../STLC3/SlowRun.lean)、[ProfileMenu](../STLC3/ProfileMenu.lean)、[RayProfiles](../STLC3/RayProfiles.lean)。`Formula.slow` 从 (mixedbounds) 得到任意两点间所需的慢片段估计。`portions` 证明每个子区间正反向的重放条件。`ray_profiles` 处理两个方向各任意有限次、可用不同参数空间的公式、顶点和跳跃。其场列表由任意固定立方体输入给出，源点要求小预算下的统一可定义描述以及真实可达性。结论仍是 §5 的射线比较，未由此直接推出主定理。

### §6 和 §10 的割线、加权源点与固定列表

[Lifts](../STLC3/Lifts.lean)、[LiftCharges](../STLC3/LiftCharges.lean)、[Starts](../STLC3/Starts.lean)、[LiftSources](../STLC3/LiftSources.lean)、[LiftLaunch](../STLC3/LiftLaunch.lean)。由射线界构造两高度和源点权。两方向从同一高度出发时分别估计正增益，跨越两高度的比较则保留两端权之和。给出紧的可定义源点集，加入原点与指定源点，选定时间上界后再给定位置价格。

[WeightedGap](../STLC3/WeightedGap.lean)、[CutRestart](../STLC3/CutRestart.lean)、[SharedCut](../STLC3/SharedCut.lean)。由两侧运动直接比较推出带价格的图间距及前缀不得返回的结论。单独处理公共轴，使用一段顶点流作为真实源点。重启允许切在片段内部，原列表上的无效位置保留零时长。

[CutBounds](../STLC3/CutBounds.lean)、[CutCases](../STLC3/CutCases.lean)、[Stage](../STLC3/Stage.lean)、[StageExists](../STLC3/StageExists.lean)。对任意两端有限片段菜单和源点族，在定向、横截、漂移平衡及幂球失败条件下，`Stage.uniform` 给出所有充分小预算上两侧共用的割线与比较界。给定长度上界后结论统一于所有合格的位置价格。由 `Stage.separated` 和 STLC 可施用 `Stage.forced`。未在此断言这些条件不相容。

### §11 保留最优性的参数选择

[BoundedModel](../STLC3/BoundedModel.lean)、[MixedSelection](../STLC3/MixedSelection.lean)。正半轴无穷小扩张中的有界见证逐坐标消去负阶，用有限基合并分母。对一般有限维参数，`Param.mixed_select_open` 可同时保留局部有限符号测试和含量词的可定义关系。只在起初的几乎稠密性论证中使用非第一纲的参数集合，结论是某个非第一纲子集的每一点都有全参数邻域上的选择，允许对独立参数求导。

[TameDerivative](../STLC3/TameDerivative.lean)、[Feasible](../STLC3/Feasible.lean)、[Bid](../STLC3/Bid.lean)。用量词刻画带参数偏导，在固定的紧可行集上把真实端点替换为局部一致的可定义代表。由 `Depot.bid_eq`、`winner_iff`、`gradient_iff` 核对原来的极小值、带权源点与时长向量的最优性、图函数在选定点的导数。

[Paid](../STLC3/Paid.lean)、[Receipt](../STLC3/Receipt.lean)、[Offers](../STLC3/Offers.lean)。对共同平面点和基价保留两个实际极小词、选中侧图函数导数、两端费用、间隙、图上违反量及其对每个位置价格的支配。比较常数和切图数据在价格之前给定。通过同时改变两端价格，先固定能对所有乘子向量给出违反的一侧。

[Recorded](../STLC3/Recorded.lean)、[RecordedDepth](../STLC3/RecordedDepth.lean)、[RecordedFamily](../STLC3/RecordedFamily.lean)。将各乘子除以同一个正乘积，基价乘回该乘积，逐位置的费用保持不变。由合并的选择定理取得真正的极小词族。`Realizes` 中包含两个具体带权源点集，`Family` 的辅助集合字段取全空间。

[FiniteRelation](../STLC3/FiniteRelation.lean)、[PowerTrack](../STLC3/PowerTrack.lean)、[Successive](../STLC3/Successive.lean)、[FreezeLayers](../STLC3/FreezeLayers.lean)。紧集上的局部有限测试给出统一的可定义子关系。通过依次取正侧极限固定有限个离散选择，将深层参数固定为正有理数，停止层置为 s，祖先各层与最后的实际基价取 s 的正整数幂。

[OfferModel](../STLC3/OfferModel.lean)、[FixedOffers](../STLC3/FixedOffers.lean)、[PriceLaw](../STLC3/PriceLaw.lean)、[Independent](../STLC3/Independent.lean)。先对每个乘子向量推出上述选择，再利用整数和有限集合的可数性固定同一组幂次。最后一次联合解析选择保留这些精确等式，可能再作一次共同整数换元。`PriceLaw.adjusted` 保证在同组的任意选定位置独立扰动价格，保持其它位置实际价格不动。

### §13 与附录 N 在真实移动源点上的计数

[Observed](../STLC3/Observed.lean)、[MovingChart](../STLC3/MovingChart.lean)、[MovingCharge](../STLC3/MovingCharge.lean)。在选定的源点弧上独立改变弧参数和各时长，用真实极小性推出最初的驻值等式。源点的权仅用来验证可行性。对整族的驻值等式求导时，终端法向量也参与求导。

[MovingSlice](../STLC3/MovingSlice.lean)、[MovingUpper](../STLC3/MovingUpper.lean)、[MovingWeak](../STLC3/MovingWeak.lean)。将初始参数的变化置零后，二阶型与纯时长二阶型一致。用两端点水平分量和初始分量共三个条件，证明 `Realizes.weak_count` 的坏对至多三个。上界中的中间项逐个保留。归一化列既可以取端点竖直向量，也可以取解析向量场经后缀推送再归一化。

[Seven](../STLC3/Seven.lean)、[StrictPairs](../STLC3/StrictPairs.lean)。在对乘子独立变动的真实族上得到余维七的下界。十一对独立位置足以得到严格对角下界。每隔一对抽样给出 `Realizes.strict_count` 的至多二十个例外。阈值在配对及系数之前选定，允许系数随小参数变化。应用到具体几何段仍需验证其配对系数、指定位置和终端导数的条件。

### §11 定价与 §12 词内选点

[SelectedWord](../STLC3/SelectedWord.lean)、[NoReturn](../STLC3/NoReturn.lean)。恢复原乘子与真实最优词的指定位置。每一个前缀，包括从零长度到整条词，投影均非零。正时间前缀还避开预留的固定半弧。与两侧源点的比较允许在一段内部截断。

[Lag](../STLC3/Lag.lean)、[Rates](../STLC3/Rates.lean)、[PriceDerivative](../STLC3/PriceDerivative.lean)。从选定的价格幂次得到基础价格和每个位置的实际收费率。证明归一化价格导数在对应收费率的半倍和一倍之间，下界严格，同组比例相等，相邻组指数差恰等于容差的指数。

[SlotSplit](../STLC3/SlotSplit.lean)、[Visit](../STLC3/Visit.lean)、[VisitCovector](../STLC3/VisitCovector.lean)、[VisitCharge](../STLC3/VisitCharge.lean)。任意解析重参数化下的词内选点，以两个具有原位置数的时长向量表示。切开位置可以同时在两侧有正时长。局部带符号流的拼接恒等式允许固定后缀、改变前缀并对参数求导。协向量由后缀在选点的状态导数拉回。式 (pre) 对移动源点也成立。

### §12 的抬升与插入

[Primitive](../STLC3/Primitive.lean)、[RadialCharge](../STLC3/RadialCharge.lean)、[VisitLift](../STLC3/VisitLift.lean)、[HeightBound](../STLC3/HeightBound.lean)、[VisitSources](../STLC3/VisitSources.lean)。通过连续函数空间中的解析叠加和区间积分构造解析原函数。对已付费用求导后，正价格导数提供严格余量，给出某个固定倍数大于一的抬升高度仍不超过已付费用。证明式 (lift)、(h)、(bothsrc) 和 (qsmall) 中的函数值界。

[Reserved](../STLC3/Reserved.lean)、[StopBarrier](../STLC3/StopBarrier.lean)、[VisitSplice](../STLC3/VisitSplice.lean)。在给每边的 n 个位置计价之前，双向菜单各取 n+k+n 个位置。同一预留菜单允许任意真实前缀、k 次插入和真实后缀。反向最优词的费用非负，配合两边端点的平面罚项和三角不等式得到终点增益小于容差与基础价格之积。后缀传递误差来自 `Plan.Fits.transport`。

[LocalMoves](../STLC3/LocalMoves.lean)、[ReplayPieces](../STLC3/ReplayPieces.lean)、[LiftBarrier](../STLC3/LiftBarrier.lean)、[Exclusion](../STLC3/Exclusion.lean)。非负时长下，原混合片段与带归一化时长参数的片段等价。复合后仍能随起点变化重放。用两个小参数的乘积滤子，证明抬升弧上所有预留插入的增益上界，继而得到 (exins)。以两个基础价格之和不超过下降量的固定倍数表示所需的参数可比性，水平误差界的系数乘以罚率可以达到二分之一。

[LeadCompare](../STLC3/LeadCompare.lean)、[RadialArc](../STLC3/RadialArc.lean)、[VisitTangent](../STLC3/VisitTangent.lean)。用共同的首项阶数比较解析弧及其径向导数。正侧半径有实解析代表，沿半径求导的水平切向量趋向单位向量。式 (qsmall) 中两个高度导数都由三倍平面罚率控制。

[VisitSlot](../STLC3/VisitSlot.lean)、[VisitChoose](../STLC3/VisitChoose.lean)、[VisitNegative](../STLC3/VisitNegative.lean)。通过指定被切开的位置和已用时长构造选点。任意相邻的有效位置，即使中间含有零时长位置，使用同一选点、同一协向量，两个配对分别等于相应的负价格。式 (negative) 中的严格负性在抬升及法向量归一化后仍成立。

### §12 的横向速度

[ArcClock](../STLC3/ArcClock.lean)、[ArcDrift](../STLC3/ArcDrift.lean)、[ArcProtected](../STLC3/ArcProtected.lean)、[ArcContact](../STLC3/ArcContact.lean)、[ArcNormal](../STLC3/ArcNormal.lean)。把式 (exins) 前的误差界加强到先取插入时限再任取误差系数。对任意解析 a 构造真实标量流 s′ = s a(s)。常值控制流与按此时间移动的抬升弧的差可联合提出 t sᵉ，其中 e 为初始速度差的消失阶。先让弧参数趋于零，再取任意小误差，最后让时间趋于零，从而限制速度差首项的方向。对负配对场，价格的消失阶不低于 e。

[PlaneTurn](../STLC3/PlaneTurn.lean)、[SlowTurn](../STLC3/SlowTurn.lean)、[TurnReturn](../STLC3/TurnReturn.lean)。慢场沿抬升弧至少消失到水平半径的阶数。约去共同幂次后可解析地选择 a，恰好消去水平切向分量。由平面拉格朗日恒等式得到式 (largetrans) 的慢场情形。只要有该横向界，实际场值与抬升场值之差除以价格趋于零，故在原投影中式 (cross) 成立且符号保持。此处涉及单个场，两个负场之间的符号一致性需要另证。

[AxisMatch](../STLC3/AxisMatch.lean)、[AxisDrift](../STLC3/AxisDrift.lean)、[FastOffset](../STLC3/FastOffset.lean)、[FastHeight](../STLC3/FastHeight.lean)、[TurnAngle](../STLC3/TurnAngle.lean)、[FastTurn](../STLC3/FastTurn.lean)。快场选取沿初始水平速度的线性坐标，用实际轴轨道的有符号时间匹配它。抬升点与轴点的差不恒为零。减去匹配时间导数乘以抬升点场值，所得切向量与该差的径向导数有相同首项。时间与其径向导数同号，故一侧的轴源比较与另一侧的法向符号给出首项高度界。该首项的水平投影垂直于初速度。由此推出 (largetrans)。合并两类得到每个负顶点场的 `Negative.crossing`，定量系数为 80b。

[TurnProject](../STLC3/TurnProject.lean)、[ProjectError](../STLC3/ProjectError.lean)、[ProjectionRate](../STLC3/ProjectionRate.lean)。以法向量核为图面分解两个向量。投影行列式由该图面上的平面雅可比主项和两个法向误差项组成。`Turn.rates` 在任意给定有限投影列表上先选共同罚率，前提是各个投影在原点的水平导数可逆。

[LiftProject](../STLC3/LiftProject.lean)、[ActualCost](../STLC3/ActualCost.lean)、[TrueProject](../STLC3/TrueProject.lean)。抬升弧的切向量落在法向量核中。对真实弧，切向量的法向量分量等于负的高度径向导数，此项除以价格趋于零。若投影在原点消去竖直方向，其竖直导数沿弧至多为水平半径的常数倍。故两种情况下都能得到投影后的符号和下界，符号按水平雅可比的符号调整。

[WordScene](../STLC3/WordScene.lean)。`Scene.forced` 组合带预留的双向比较和分层价格的选择。在定理前提与整球结论失败下给定两侧源族、菜单和位置树，任意充分小的固定时限都有一个方向产生这样的最优词。两侧源点都保留，价格规律和真实最优性同时成立。

[SlotStrip](../STLC3/SlotStrip.lean)、[SlotPick](../STLC3/SlotPick.lean)、[SlotSweep](../STLC3/SlotSweep.lean)、[SlotRatio](../STLC3/SlotRatio.lean)。以词参数和段内已用时间为变量联合解析延拓。`Pick` 经正向幂次换元后允许零时长和端点。选点时间的导数只增加行列式第二列的倍数。增加一个同时趋零的正变量做解析曲线选择，得到整段统一的下界。

[SlotStrong](../STLC3/SlotStrong.lean)、[SlotProject](../STLC3/SlotProject.lean)、[SlotSign](../STLC3/SlotSign.lean)、[SlotAlign](../STLC3/SlotAlign.lean)、[TurnConflict](../STLC3/TurnConflict.lean)。在每个有效段证明式 (cross) 的统一版本和段内符号恒定。段端点使用同一不等式。若存在不同符号，则由 `Scene.conflict` 得到在同一选点负配对且抬升行列式乘积严格为负的两个顶点场。全词的共同符号还需要排除这个分支。

### §9 第一小节的奇异标量方程

[SingularScale](../STLC3/SingularScale.lean)、[SingularExact](../STLC3/SingularExact.lean)。对解析右端 B、B(0,0) = 0、正时间侧局部高度 Lipschitz 常数小于正整数 N，证明径向方程 s g′ + N g = B(s,g) 的解析解存在。重新缩放加权不动点，利用唯一性识别不同时间的轨道，再由积分基本定理得到精确等式。

[FiniteGerm](../STLC3/FiniteGerm.lean)、[SingularLaw](../STLC3/SingularLaw.lean)、[DefectLimit](../STLC3/DefectLimit.lean)、[DefectStep](../STLC3/DefectStep.lean)。把 H 写成 t f，A(t,x) 表示在 t x 处取值且已在两端截断的斜率。这里的假设为 A 有界、可定义且关于 x 的 Lipschitz 常数至多 1/4，覆盖第二小节所需的 1/10。这里未主张第一小节中任意 δ < 1 的版本。令 R(f) = f + t f′ − A(t,f)。有界 Puiseux 芽的对数导数 t f′/f 在非零时极限非负，所以 R 严格保序且 |f−g| ≤ 2|R(f)−R(g)|。若 R(f) 非零，可用系数方程的根 y 修正到 f + R(f)y，使新残差与旧残差之比趋于零。

[DefectTube](../STLC3/DefectTube.lean)、[DefectImmediate](../STLC3/DefectImmediate.lean)、[DefectPrepare](../STLC3/DefectPrepare.lean)、[DefectCenter](../STLC3/DefectCenter.lean)、[DefectWindow](../STLC3/DefectWindow.lean)。直接在有界 Puiseux 芽中反证。若不存在精确解，各候选 f 的误差区间 |x−f| ≤ 8|R(f)| 形成真滤子基。在此滤子上 (x−f)/R(f) 有非零极限，因而可直接应用 §4 中的解析准备。再改进一次残差，就得到以改进后候选为中心、残差为尺度的整段窗口上的同一解析表达式。

[DefectChange](../STLC3/DefectChange.lean)、[DefectPole](../STLC3/DefectPole.lean)、[DefectLipschitz](../STLC3/DefectLipschitz.lean)、[DefectRoot](../STLC3/DefectRoot.lean)。共同正整数幂换元 t = sᵈ 后，差商的有界性去掉极点。在修正方程两边同时加入 N g，使右端的 Lipschitz 常数不超过 N − d/2。应用上述解析解，再换回原变量得到 R = 0，导出矛盾。`Singular.Law.exists_root` 没有预设可定义解或近似族存在。

[SingularHeight](../STLC3/SingularHeight.lean)。从 f 得到 H(t)=t f(t)。`Law.solve` 给出 H(0)=0、Puiseux 展开、绝对连续性、斜率方程及 |H(t)|≤Kt。`Law.chase` 直接从残差的严格保序性给出 (critdiff) 中的严格正性和最后的上界 2t d(t)。这里唯一性已对有界 Puiseux 解验证。

### §9 第二小节的有限位置选择

[FibreDerivative](../STLC3/FibreDerivative.lean)、[FibreEnds](../STLC3/FibreEnds.lean)、[FibreExtend](../STLC3/FibreExtend.lean)。对可定义标量函数，最后一个变量的导数、可微性和单侧极限也可定义。用上下端的单侧极限连续填充开区间，保留水平约束。

[PositionEdge](../STLC3/PositionEdge.lean)、[PositionDescent](../STLC3/PositionDescent.lean)。使用坐标 ((t,v),a) 且 v = z/t，`Position.Strip` 采用归一化高度上的 1/10-Lipschitz 条件、关于水平位置的一阶连续导数以及斜率绝对值界 M < C。沿水平位置导数的非负集向左取边界，或沿非正集向右取边界。在原点两侧都可能有水平平坦段。

[PositionValue](../STLC3/PositionValue.lean)、[PositionGraph](../STLC3/PositionGraph.lean)、[PositionPassage](../STLC3/PositionPassage.lean)。对可微的驻点分支 χ，固定高度后，水平复合导数为零，所以移动临界值仍满足 1/10 的高度 Lipschitz 界。用中值定理延至闭区间。中间位置用介值定理得到，`Passage.sign` 给出后面 (derbetween) 所需的非负水平导数。

[PositionChart](../STLC3/PositionChart.lean)、[PositionTame](../STLC3/PositionTame.lean)、[PositionHorizontal](../STLC3/PositionHorizontal.lean)、[PositionBand](../STLC3/PositionBand.lean)、[PositionVertical](../STLC3/PositionVertical.lean)。水平位置由有限个可定义函数覆盖，垂直方向再对有效集及可微有效集取边界。每个固定 t 的单变量截面在任意点的右边都有解析区间，保证所有不可微点均被边界情况捕获。单点和区间分开处理。

[PositionChoice](../STLC3/PositionChoice.lean)、[PositionActual](../STLC3/PositionActual.lean)。`Strip.positions` 给出先于测试弧的有限集。对每条测试弧，`Wins` 同时给出式 (between)、辅助高度 Hc、夹在 Hc 与 H 之间的截断高度、在该高度的导数等式以及中间驻点。`Strip.actual_positions` 对每个位置另解 (actual)，得到有限个与测试弧无关的实际高度和严格比较。

### §9 两个非减坐标的运动

[MotionFollow](../STLC3/MotionFollow.lean)、[MotionRescale](../STLC3/MotionRescale.lean)、[MotionPower](../STLC3/MotionPower.lean)。给定曲线 q 和非负系数 cᵢ，满足 t q′ = ∑ cᵢ Xᵢ(q)，且 q 和各 cᵢ 都是趋零的可定义芽。换元 t=sᵈ 后，用解析差商消去时间密度中的除法，再应用闭立方体中控制的时间变换。结果为原系统的真实可达性，允许 cᵢ/t 无界。

[Supply](../STLC3/Supply.lean)、[SupplyArc](../STLC3/SupplyArc.lean)、[SupplyAppend](../STLC3/SupplyAppend.lean)。`Supply` 封装紧致、可定义、包含原点且统一可达时间为 O(τ) 的源集。可作有限并，或再接时长在 [0,τ] 的常值控制。`Weighted.supply` 先固定源集，随后对每个小 τ 得到曲线的一小段。

[TraverseStop](../STLC3/TraverseStop.lean)、[TraverseLine](../STLC3/TraverseLine.lean)、[TraverseWedge](../STLC3/TraverseWedge.lean)。沿闭区间上的连续轨道，证明保持在给定坐标图内直至命中目标。用 ρ 的轨道导数 ≥ 1 控制命中时间，楔形区的三个高度边界分别用单侧导数守住。末端与测试高度严格分离。

[CoordinateFlow](../STLC3/CoordinateFlow.lean)、[MonotoneChart](../STLC3/MonotoneChart.lean)、[CoordinateSegment](../STLC3/CoordinateSegment.lean)、[CoordinateTime](../STLC3/CoordinateTime.lean)。`Chart` 使用两个真实顶点场及其解析第一积分。逆映射只要求在正 t 的带状区上局部解析。以趋零的 ρ(t) 同时控制 t 除以两个正坐标速度及上述命中时间。`axis_step` 和 `time_step` 证明两种末段都能在任一预先给定的小时间内完成。

[CoordinateLane](../STLC3/CoordinateLane.lean)、[CoordinateFollow](../STLC3/CoordinateFollow.lean)、[CoordinateGraph](../STLC3/CoordinateGraph.lean)。从 0 ≤ B ≤ 2t 及 Puiseux 性推出 B′ 有界且最终非负。分别用 t B′/(Ea) 和 t/(Wt) 作两项系数，通过三坐标导数的联合单射性验证状态方程。`Chart.graph_supply` 将每条所选图弧放入真实源集。

[CoordinateSwitch](../STLC3/CoordinateSwitch.lean)、[CoordinateSupply](../STLC3/CoordinateSupply.lean)。B(T) ≤ A(T) 时直接或沿第一场命中。B(T) > A(T) > 0 时，取 B(t*)=A(T)，证明对整个 [t*,T] 有 A(t) ≤ A(T) ≤ B(t)，再沿第二场命中。A 恒零时单独解轴上的实际方程。`MonotoneChart.Chart.sources` 先于任意测试位置、测试高度选择源集。对每个足够小的源集预算 τ、每条测试弧和每个足够小的 T，都能找到同一水平坐标严格更低的状态。

[ScaledStrip](../STLC3/ScaledStrip.lean)、[ScaledKernel](../STLC3/ScaledKernel.lean)。在紧矩形 0 ≤ a/t ≤ 2、|z/t| ≤ C 上用缩放参数趋零时的解析常值截面给出一致斜率界和归一化高度上的 1/10-Lipschitz 估计。

### §9 独立快场及 §12 的应用

[CoordinateInverse](../STLC3/CoordinateInverse.lean)、[DualBox](../STLC3/DualBox.lean)、[DualChart](../STLC3/DualChart.lean)。在独立方向的第一积分坐标中，速度在原点归一为 1，取时钟 2t。将 WZ/Wt 在 (t,t u,t v) 求值，缩放后解析且 t=0 时恒为零，因而满足前述带状估计。

[CoordinateDial](../STLC3/CoordinateDial.lean)、[CoordinateTrial](../STLC3/CoordinateTrial.lean)、[CoordinateGain](../STLC3/CoordinateGain.lean)。只需测试曲线在正幂换元后解析。正时间坐标在半轴上有 Puiseux 逆，链式法则将原参数上的严格不等式传递到按 t 参数化的高度。逆坐标映射的二点差商保留严格正收益，无需事先限制高度差的消失阶。

[CoordinateGradient](../STLC3/CoordinateGradient.lean)、[DualTrial](../STLC3/DualTrial.lean)。用坐标逆映射的微分拉回协向量，直接由 nE,nW < 0、n 消去弧切向量和正高度分量推出测试不等式。用于 §12 的版本假定法向量在零点连续并在原垂直向量上归一为 1。

[FirstIntegrals](../STLC3/FirstIntegrals.lean)、[DualAxis](../STLC3/DualAxis.lean)、[FastAnchor](../STLC3/FastAnchor.lean)、[IndependentSource](../STLC3/IndependentSource.lean)。沿实际顶点流回到横截面构造两个第一积分，证明微分是原点所需的对偶形式。合并两坐标次序，在原状态空间得到 `Anchor.independent`。反向时间按反系统及负高度处理。

[AnchorOffset](../STLC3/AnchorOffset.lean)、[AnchorSign](../STLC3/AnchorSign.lean)、[IndependentSign](../STLC3/IndependentSign.lean)。用抬高点与真实快场轴匹配后的首项，计算转向行列式与横截第一积分的符号关系，并控制两种高度。当两个转向符号相反，两坐标同号，可按需要统一反向。

[IndependentExclusion](../STLC3/IndependentExclusion.lean)、[IndependentVisit](../STLC3/IndependentVisit.lean)、[IndependentPairs](../STLC3/IndependentPairs.lean)。`independent_pairs` 在选择极小族之前合并全部独立顶点对的正反时间源集。`Scene.excluded` 用式 (bothsrc) 排除命中的弧，`Scene.remaining` 把有符号变化的情形缩至初速度相关的两场，仍包括慢场。


### §9 同向平行快场的坐标与接触阶

[TiltGain](../STLC3/TiltGain.lean)、[TwinSecant](../STLC3/TwinSecant.lean)、[TwinAlign](../STLC3/TwinAlign.lean)。这里直接针对 §12 中的排除目标。两横向坐标 t,b 沿测试弧同增，R=t+b 在原点微分为零。在源点的纵向坐标处选同一测试弧上的点。此时 |Δt| ≤ |ΔR|，而 |ΔR| 对横向两坐标的差有任意小的 Lipschitz 界。由测试高度相对于 t 的割线界，严格高度优势在此比较中保留。`Inverse.match_arc` 得到原坐标下的严格正收益，比较参数也趋于零。该结论用于否定沿整条弧的非正收益，未声明在原参数处截断源轨道的单独命题。

[FastChannel](../STLC3/FastChannel.lean)、[ChannelRate](../STLC3/ChannelRate.lean)、[TwinBox](../STLC3/TwinBox.lean)。用纵向坐标及两个第一积分给出正则流盒。中心轴上的场导数等于纵向速度乘纵向导数。两套流盒的横向和及高度差在原点微分为零。

[TwinWitness](../STLC3/TwinWitness.lean)、[TwinOrder](../STLC3/TwinOrder.lean)、[TwinRates](../STLC3/TwinRates.lean)。有一条满足两坐标正性和高度界的弧时，先把比较拉回到整个正半轴。由解析性得到轴上 R 的有限阶 k+1 ≥ 2，首项系数 c > 0，高度差在同阶的系数 e 允许为零。证明两轴差为 O(x^(k+1))，换序后 c 不变而 e 反号。在同一轴上得到两坐标速度和高度速度的 k 阶展开。

[ScaleAxis](../STLC3/ScaleAxis.lean)、[ScaleChange](../STLC3/ScaleChange.lean)。使用坐标 (x,xᵏu,xᵏv)，R 可解析地除以 x^(k+1)。对正解析因子 g，建立变换 (x,u,v) ↦ (xg,u/gᵏ,v/gᵏ) 的解析双向局部逆，使纵向坐标可以换成 R 的正 (k+1) 次方根。


[ScaleEntry](../STLC3/ScaleEntry.lean)、[ScaleRegion](../STLC3/ScaleRegion.lean)、[TwinRoot](../STLC3/TwinRoot.lean)、[TwinBranch](../STLC3/TwinBranch.lean)、[TwinSection](../STLC3/TwinSection.lean)。在 t > 0、0 ≤ b ≤ 2t、|z| ≤ C t 上得到精确的局部逆 `Branch.decode`，并验证正纵向坐标、双向逆、统一趋于零和可定义性。对 t = 0 不要求逆解析。

[RootClock](../STLC3/RootClock.lean)、[TwinClock](../STLC3/TwinClock.lean)、[TwinSlope](../STLC3/TwinSlope.lean)、[TwinChart](../STLC3/TwinChart.lean)、[TwinRecover](../STLC3/TwinRecover.lean)。§9 平行同向情形的时长上界由 t 的正 (k+1) 次根的常数倍给出。两个坐标速度的下界和归一化斜率的 Lipschitz 界均在整条带上成立。源位置选择前先构造 `Chart`，`Branch.recover` 验证给定弧的三坐标落在同一逆分支。

[TrialResponse](../STLC3/TrialResponse.lean)、[ChannelConflict](../STLC3/ChannelConflict.lean)、[ChannelAxis](../STLC3/ChannelAxis.lean)、[TwinOrientation](../STLC3/TwinOrientation.lean)。用同一法向量对弧切向量和两个场的取值推出斜率差与行列式的关系。由横向偏移的首项定出行列式的符号。`gains_fixed` 用固定源纤维和测试弧的可定义性把重参数上的正收益转回每个充分小的原参数。

[TwinTrial](../STLC3/TwinTrial.lean)、[TwinSource](../STLC3/TwinSource.lean)。§12 需要的同向平行比较。先判断能否出现任意一条见证弧，从轴线确定阶数、系数和条带宽度，分别对两种坐标次序选源。随后任意测试弧才进入量词。`Twin.sources` 对真实可达源给出严格正收益，适用于任意固定的水平误差惩罚。

[OpposedReverse](../STLC3/OpposedReverse.lean)、[TwinSector](../STLC3/TwinSector.lean)、[ParallelSupply](../STLC3/ParallelSupply.lean)、[ParallelPairs](../STLC3/ParallelPairs.lean)。直接从同向正比例初速度选择公共纵向线性坐标和一对横向微分相反的第一积分。覆盖两个横向符号并证纵向不可能为零。反向系统使用原时域上的负时间轴线恒等式。合并独立初速度的结果得到 `MonotoneChart.fast_pairs`，适用于全部有限输入维数。在没有上述比较的情况下，两个快场若转向冲突，`Opposed.antiparallel` 证明初速度为反向正比例。


### 第 9、12 节的慢场和快慢比较

[Brake](../STLC3/Brake.lean)、[WeakConflict](../STLC3/WeakConflict.lean)、[StillMenu](../STLC3/StillMenu.lean)、[FiniteMenus](../STLC3/FiniteMenus.lean)。用两个初速度反向的顶点的凸组合在原闭立方体内消去初速度。所有静止顶点和这些组合构成有限集合 `System.still`。恒定控制由可切割的解析轨道实现，`has_still` 给出统一可用的菜单。快场比较失败后，`Scene.slow_failure` 把转向冲突化为快慢弱冲突或两个慢场的严格冲突。

[ChannelPlane](../STLC3/ChannelPlane.lean)、[ChannelVisit](../STLC3/ChannelVisit.lean)、[ChannelMargin](../STLC3/ChannelMargin.lean)。对快场取解析坐标，在正横向参数下 `Scene.strong_conflict` 给出严格正的行列式，且斜率差所给的余量至少是价格的某个固定正倍数。此处仍保留价格的量级。

[AnalyticPressure](../STLC3/AnalyticPressure.lean)、[PressureDescent](../STLC3/PressureDescent.lean)、[PowerPressure](../STLC3/PowerPressure.lean)、[FixedPass](../STLC3/FixedPass.lean)。对应 `fastslow.tex` 中的端点论证。对解析差值 f(s,r) 若先固定任意小正 s 后缩小 r，始终有 f ≤ 0 和 ∂ₛ f > C f，且 f(0,r) = 0，则推出矛盾。先在 r = 0 用首项排除非零情形，再除以 r 重复，最后用有限阶性。对分数幂曲线先同时作两个参数的整数次幂代换。

[SlowBox](../STLC3/SlowBox.lean)、[SlowTrack](../STLC3/SlowTrack.lean)、[SlowScale](../STLC3/SlowScale.lean)、[SlowBoundary](../STLC3/SlowBoundary.lean)、[SlowDefect](../STLC3/SlowDefect.lean)。快轴上慢场的横向和高度分量有共同起始阶 k，横向首项 c > 0。从轴上 r 出发用慢场走 s 后，横向坐标为 s rᵏ 乘以正解析单位。在 B(t)ᵏ = O(t)、t = o(A(t)ᵏ) 下，固定 s 后该轨道落在 B 和 A 之间。高度差的导数由整个区间的斜率不等式和局部 Lipschitz 性控制。

[ChannelAdvance](../STLC3/ChannelAdvance.lean)、[SlowSupply](../STLC3/SlowSupply.lean)。`Outward.small_end` 将上述结论转为固定的快、慢、快三段真实源。先选源，再任取小时间预算、水平惩罚和测试弧。严格收益对全部充分小的参数成立。


[SlowSlope](../STLC3/SlowSlope.lean)、[SlowRegion](../STLC3/SlowRegion.lean)、[SlowStrip](../STLC3/SlowStrip.lean)。在坐标 (x,t/xᵏ,z/xᵏ) 的零点附近构造解析斜率。对任意固定的高度范围，在一条统一选定的条带上得到横向速度下界和相对高度方向的 Lipschitz 常数 1/10。允许高度首项 e 非零。

[OuterRates](../STLC3/OuterRates.lean)、[OuterDensity](../STLC3/OuterDensity.lean)、[OuterGraph](../STLC3/OuterGraph.lean)。对 B → 0 且 t = o(Bᵏ) 的选定位置，证明对数速度有正下界。用条带上实际解的导数恢复原坐标中的快、慢两控制时间密度。`Outward.graph_supply` 验证非负性、趋零性和原系统的可达性。

[BackFlow](../STLC3/BackFlow.lean)、[BackSpeed](../STLC3/BackSpeed.lean)。把从目标出发的反向流与快轴上的参考流相减。解析分解给出纵向坐标除以 A 趋于 1，另外两坐标除以 Aᵏ 趋于 0。目标参数和反向时长独立趋零，故能控制整个缩短的时间区间。

[TerminalBound](../STLC3/TerminalBound.lean)、[BackStop](../STLC3/BackStop.lean)、[BackMeet](../STLC3/BackMeet.lean)、[BackDuration](../STLC3/BackDuration.lean)。`Outward.stop` 给出反向流首次遇到选定曲线或到达横向零水平的点，走时不超过 T / ((c/2)(A(T)/2)ᵏ)。位置差乘以横向坐标，在零水平仍连续。比较导数排除跨越目标弧。高度差乘以指数因子后严格增加，含只知连续的终点。

[BackGain](../STLC3/BackGain.lean)、[OuterServe](../STLC3/OuterServe.lean)、[OuterFinish](../STLC3/OuterFinish.lean)、[OuterPositions](../STLC3/OuterPositions.lean)。对应 `pairs.tex` 的 `prop:fs` 在后文所需的原坐标比较。严格高度差经同一时长的正向流传递，余项相对于该差可控。`Outward.sources` 先固定有限源的并，再处理任意足够小的时间上界、固定水平惩罚和测试弧。分别处理 Bᵏ = O(t)、B → 0 且 t = o(Bᵏ)、B 有正极限。该声明直接给出每个固定惩罚下的严格收益，未另选一个同时适用于所有惩罚的单值见证函数。


[ChannelMinor](../STLC3/ChannelMinor.lean)、[SlowChallenge](../STLC3/SlowChallenge.lean)、[SlowParameter](../STLC3/SlowParameter.lean)。在快场坐标 (X,t,Z) 内，利用转向的定量比较，得到 (X,Z) 两行行列式的绝对值至多是 (X,t) 两行行列式绝对值的一个常数倍。重参数化后后者对应论文 L，速度余量严格等于 D，保留价格下界。

[AxisGrowth](../STLC3/AxisGrowth.lean)、[ChannelReverse](../STLC3/ChannelReverse.lean)、[ContestReverse](../STLC3/ContestReverse.lean)。由两个行列式的界排除横向首项缺失，保留原竖直方向，省去 `orientation.tex` 中用于保证该阶的初始剪切。在反向系统的 (−X,t,−Z) 中验证 L、D 不变，另一行列式变号。

[SlowOrders](../STLC3/SlowOrders.lean)、[SlowAtlas](../STLC3/SlowAtlas.lean)、[SlowReduction](../STLC3/SlowReduction.lean)。对固定系统和标架，在最优词之前选定有限个快场流盒、两个横向符号、每个慢场的轴上阶和统一源。轴上恒零单独标记。`Scene.local_failure` 证明排除上述源比较后，若转向不一致，必有一个选点产生局部尺度的快慢冲突或两个慢场的冲突。两类仍需短路径论证。



[FiniteForm](../STLC3/FiniteForm.lean)、[FactorForm](../STLC3/FactorForm.lean)、[FactorExtend](../STLC3/FactorExtend.lean)、[RelativeChange](../STLC3/RelativeChange.lean)、[ParameterBase](../STLC3/ParameterBase.lean)、[LastVariable](../STLC3/LastVariable.lean)。对应 `profiles.tex` 中按最后一个变量准备函数的一步。在任意超滤子上，把所有底函数和与图像之差作为允许相对扰动的量。用已证的有序参数扩张证明每个可定义输出可以写为中心标量乘极限为一的解析表达式，每个表达式仅用有限个扰动量。

[RelativeAnalytic](../STLC3/RelativeAnalytic.lean)、[FiniteTransport](../STLC3/FiniteTransport.lean)。`Last.transport` 把上述有限性转成可用于任意后续参数域与变量的有限测试。取对角值得到归一化分母，分母来自解析单位，中心值为零时也适用。

[TimeSlide](../STLC3/TimeSlide.lean)、[NearestCenter](../STLC3/NearestCenter.lean)、[TameRectangle](../STLC3/TameRectangle.lean)。`FreeTime.rectangle` 在时间中心与各底图像分离时给出 `lem:rectangle` 的解析表示部分。竖向张开量使用有符号差 H−β，最近图像保证混合系数绝对值不超过一。先固定同一 β 再允许任意维数的局部变量和任意解析小扰动。还需对具体测试曲线选取时间中心、估计 H−β 的变化和导数。

[LocalPack](../STLC3/LocalPack.lean)、[BulkPack](../STLC3/BulkPack.lean)、[PackNormalize](../STLC3/PackNormalize.lean)、[PackDerivative](../STLC3/PackDerivative.lean)。用中心指标与变量邻域的乘积滤子表示统一半径。`Pack` 允许收敛的有限维参数，`Bulk` 另允许一个任意标量。证明 `lem:normalize` 所用的消去标量、局部解析性、复合和求导。


[ODEPath](../STLC3/ODEPath.lean)、[ODEEndpoint](../STLC3/ODEEndpoint.lean)、[ODELaw](../STLC3/ODELaw.lean)、[ODEParameters](../STLC3/ODEParameters.lean)。从连续路径空间上的解析代入和算子方程推出局部解析流。截短路径的归一化积分方程和局部唯一性推出端点方程，微积分基本定理给出双向时间的导数。增广状态包含常参数和单位速度时钟，投影后得到 `LocalODE.parameters`，无需关于控制连续性的额外假设。

[PackSolution](../STLC3/PackSolution.lean)。`pack_solution` 在固定大小的联合邻域上将解析右端变为解的解析族，并验证初值和微分方程，含任意完备实赋范状态空间。另有对中心具有统一正下界的解析函数取平方根的封闭性。


[CurveWidth](../STLC3/CurveWidth.lean)、[PackFibre](../STLC3/PackFibre.lean)。`tower u v` 表示先取测试弧指标，再取该弧的半径。可从统一表示限制到单条弧，也可以按每条弧取一次正宽度，在归一化区间上恢复统一界。宽度函数的自变量只有弧指标。

[CommonForm](../STLC3/CommonForm.lean)、[CommonCompose](../STLC3/CommonCompose.lean)、[CommonBounds](../STLC3/CommonBounds.lean)、[CommonSolution](../STLC3/CommonSolution.lean)。按弧缩放的函数族对加减乘、求导、单变量及双变量复合封闭。`CommonForm.solution` 允许各条弧的界不同，时间和状态可分别缩放，保持共同解析表示。还原后验证每条弧上的初值、方程与局部解析性。


[CompactProfile](../STLC3/CompactProfile.lean)、[ProfileExtraction](../STLC3/ProfileExtraction.lean)。`CommonForm.pattern` 在逐弧归一化函数趋于一时提取同一个平方系数公式。紧集是有限维闭球乘闭区间，允许时长从零到界内的任意截短。将公式转成有限菜单还要在对应测试族上使用 `finite_witness`。

[FreeCenter](../STLC3/FreeCenter.lean)、[CommonRectangle](../STLC3/CommonRectangle.lean)、[StableInterval](../STLC3/StableInterval.lean)、[StableBound](../STLC3/StableBound.lean)、[HeightRectangle](../STLC3/HeightRectangle.lean)。按顺序取测试弧、时间中心和半径，`free` 对任意底函数证明小正时间 T 可用宽度 T/2。用联合展开得到时间小区间上的相对变化界，`HeightBox.estimate` 给出 `eq:beta` 的值和导数界。此处用延拓右邻域滤子的超滤子 `tiny` 表达任意小半径上的测试。这一形式用于反驳对所有充分小半径成立的插入排除，尚未从该局部形式推出短路径结论。

[CriticalRow](../STLC3/CriticalRow.lean)、[CriticalPositions](../STLC3/CriticalPositions.lean)、[TinyInterval](../STLC3/TinyInterval.lean)。`window.tex` 中 `eq:Xroot` 的内部位置。对正、负速度分别下降、上升，选取导数符号的边界，可容许平坦段。对所有搜索区间和所有测试斜率，位置来自同一有限集合。`fixed_branch` 由可定义判定从中心点推广到有统一半径的小区间。

[StableFibre](../STLC3/StableFibre.lean)、[StrongRectangle](../STLC3/StrongRectangle.lean)、[WindowField](../STLC3/WindowField.lean)。证明相对变化在各弧上保持零值，选取内部临界位置后，可同时纳入位置、商、两个速度和临界方程的残差。


[WindowPivot](../STLC3/WindowPivot.lean)、[StationaryDerivative](../STLC3/StationaryDerivative.lean)。`Search.pivot` 合并有限位置选择和矩形。证明临界方程在矩形上恒成立，时钟速度非零。`stationary_identity` 直接微分商与分母的乘积，消去位置导数。

[WindowRow](../STLC3/WindowRow.lean)、[TrackControl](../STLC3/TrackControl.lean)、[PivotTrack](../STLC3/PivotTrack.lean)。把场写成平移时间 t 以及 (Z,X) 坐标。与 `eq:hrect` 等价的有符号高度差可反解出原高度。`joint` 和 `panels` 分别保留先于弧的公式和各弧上的相对变化。`best_curve` 证明所选位置在测试高度处属于开区间，且 D 严格超过 λ。还需控制辅助高度下的位置和速度。

[PackLipschitz](../STLC3/PackLipschitz.lean)、[WindowRegion](../STLC3/WindowRegion.lean)、[WindowVertical](../STLC3/WindowVertical.lean)、[WindowStrip](../STLC3/WindowStrip.lean)。在相对测试图的坐标里验证值、偏导数与 Lipschitz 界。局部曲线的表示只用于估计。窄区间的端点、价 λ 和所选位置的要求在 `Strip` 中逐项列明，仍须从窗口命题的输入构造。

[RateBounds](../STLC3/RateBounds.lean)、[RateVertical](../STLC3/RateVertical.lean)、[RateMismatch](../STLC3/RateMismatch.lean)。对应 `window.tex` 的临界值导数与相对高度估计。允许带符号的中心速度 F。先把 λ 夹在商与测试斜率的差值估计里，再控制临界值沿高度方向的变化，无需控制临界位置的高度导数。

[HeightEquation](../STLC3/HeightEquation.lean)、[HeightBounds](../STLC3/HeightBounds.lean)、[HeightSolution](../STLC3/HeightSolution.lean)。以 t=Fu 为时钟，中心高度差的绝对值至多 λ 时固定相对高度，较大时解临界斜率方程。`Joint.solve` 同时给出统一解析表示和各条弧上的方程。

[ErrorGrowth](../STLC3/ErrorGrowth.lean)、[GuideHeight](../STLC3/GuideHeight.lean)。用对称闭区间上的最大值和导数界推出双向的短时间估计。`VPath.error` 证明 `eq:Zsmall` 所需的高度误差除以 λ 趋零，极限同时涉及半径与 u。因此对每个给定误差容许量可以选取与半径无关的小区间。


[RowVariation](../STLC3/RowVariation.lean)、[MarginLower](../STLC3/MarginLower.lean)、[BandBarrier](../STLC3/BandBarrier.lean)、[GuideBand](../STLC3/GuideBand.lean)。沿辅助高度和实际高度之间的整段，在同一临界分支上有 D 大于 7λ/8。两端点的 D 至多为 3λ/4，故由介值定理临界位置不能越出区间。

[WidthDerivative](../STLC3/WidthDerivative.lean)、[GuideShift](../STLC3/GuideShift.lean)、[GuideGain](../STLC3/GuideGain.lean)。把位置差除以中心宽度，再用解析归一化和求导给出 `eq:Bgood` 的最后一项。`VPath.coefficient` 是 `eq:alphaL` 的中心尺度形式，分母是 L(0)。这里 0 表示平移后的内部时间中心。

[JointPace](../STLC3/JointPace.lean)、[TraceProfile](../STLC3/TraceProfile.lean)。证明 `eq:alpha` 的时钟方程和位置方程。`Joint.profiles` 在 `Joint` 共同表示和逐弧 `Thin` 条件下，为中心段选出紧参数平方系数族，可用于任意足够短的截段。后续还要核验 `eq:Xstar` 的位置校正、两端连接和进入分情形的条件。


[WindowPilot](../STLC3/WindowPilot.lean)、[PilotShift](../STLC3/PilotShift.lean)、[PilotError](../STLC3/PilotError.lean)、[PilotBand](../STLC3/PilotBand.lean)。对 `eq:Xstar` 求解位置差方程，`Pilot.position_eq` 给出无误差的水平速度。位置差和时钟误差除以 λ 都趋零。连接原位置和校正位置的每一点满足 D 大于 3λ/4，故校正后仍在同一区间。

[ReferencePiece](../STLC3/ReferencePiece.lean)、[PilotBoost](../STLC3/PilotBoost.lean)、[CorePiece](../STLC3/CorePiece.lean)、[PilotCore](../STLC3/PilotCore.lean)。`ReferenceAt` 把 H' 乘时钟误差计入竖直附加速度 k，`Pilot.boost_bound` 核验 k 至少为 λ/2。剩余时钟误差至多为 ηk，水平方向速度误差为零。`Joint.cores` 给出临界分支情况下的中央段，长度可压到任意给定上界且在选定后与半径无关，两端都位于区间。质量下界为某个正常数乘平移中心的 d 值。


[PackFlow](../STLC3/PackFlow.lean)、[RowCruise](../STLC3/RowCruise.lean)、[FreeCruise](../STLC3/FreeCruise.lean)。允许初值在统一小邻域内变化。对 `eq:refW` 以时间坐标和水平偏差为状态，验证偏差导数为 −L。两种时间方向都在同一流上定义。

[CruiseStep](../STLC3/CruiseStep.lean)、[HorizontalStep](../STLC3/HorizontalStep.lean)、[WallHit](../STLC3/WallHit.lean)、[EastWall](../STLC3/EastWall.lean)、[WestWall](../STLC3/WestWall.lean)、[WallLinks](../STLC3/WallLinks.lean)。`wall_hit` 用移动边界处的导数严格比较和中值定理给出首次碰到测试曲线的时间。左边反向求解后的段仍按正常的正时间执行。

[NarrowCorridor](../STLC3/NarrowCorridor.lean)、[CorridorScale](../STLC3/CorridorScale.lean)、[CorridorWalls](../STLC3/CorridorWalls.lean)、[CorridorLinks](../STLC3/CorridorLinks.lean)。从两端点相对 A 的稳定性和宽度除以 L 趋零推出速度界。`Corridor.links` 对给定容许时间和邻域，一致地给出小区间内每一点的进出连接。

[ThreeSteps](../STLC3/ThreeSteps.lean)。`Joint.windows` 合并两端连接和临界分支中央段，给出 `prop:window` 在这个分支的逐点形式。还需从测试弧族构造这些输入，以及核验其他分支和原坐标下的运动。


[ReferenceDrive](../STLC3/ReferenceDrive.lean)、[DriveBox](../STLC3/DriveBox.lean)、[StraightCruise](../STLC3/StraightCruise.lean)、[StraightTravel](../STLC3/StraightTravel.lean)、[RoomWindow](../STLC3/RoomWindow.lean)、[DriveRatio](../STLC3/DriveRatio.lean)。若一侧有宽度为 L 的固定正倍数的可用区间，就能用 W 和 E 完成比较。`growth_nonneg` 使 L 中心值为零时也能直接处理。该条件覆盖 L=O(d)，若条件失败则 d/L 趋于零。

[MarginExit](../STLC3/MarginExit.lean)、[WindowComponent](../STLC3/WindowComponent.lean)、[ComponentRegular](../STLC3/ComponentRegular.lean)。用达到 d/2 的首个位置和坐标界定义闭区间的两端，并核验闭区间内的余量。先取固定小坐标界；为判定可作水平运动的情况，再按 L 的倍数取子区间。

[WindowRoom](../STLC3/WindowRoom.lean)、[WindowPeak](../STLC3/WindowPeak.lean)、[PeakSmall](../STLC3/PeakSmall.lean)。推导 `eq:thin` 两项及端点值。对中心处的每一侧，若延伸长度相对 L 不趋于零，则可用该方向的宽区间；否则两侧同时为小量，端点处 D 恰为 d/2，最大值相对 L 也趋于零。


[SlowClock](../STLC3/SlowClock.lean)、[StationaryPiece](../STLC3/StationaryPiece.lean)、[HoldingCore](../STLC3/HoldingCore.lean)。如果 |f|/D 没有统一正下界，对给定容许量可在任意小邻域内选到可停留点。用 −a 和 1 作常系数，直接核验 k=−g 和时钟误差。此论证无需对最小化点的正则性作假设。

[WindowFee](../STLC3/WindowFee.lean)、[PreparedWindow](../STLC3/PreparedWindow.lean)、[PreparedThin](../STLC3/PreparedThin.lean)。`Channel.split` 合并宽区间、停留和快速时钟分支。取 λ 等于平移中心处最大余量的 7/10，核验临界位置搜索的全部不等式，并由速度下界控制 λ/|F|。

[PackTranslate](../STLC3/PackTranslate.lean)、[StableTranslate](../STLC3/StableTranslate.lean)、[RowSlide](../STLC3/RowSlide.lean)、[PreparedSlide](../STLC3/PreparedSlide.lean)、[TravelSlide](../STLC3/TravelSlide.lean)、[WindowReturn](../STLC3/WindowReturn.lean)。两次选择时间中心所需的平移。可在任何足够近的固定中心再次使用解析表示、相对变化和小量比值；返回时标量系数上界可以依赖选定的空间邻域，先于时间和误差要求。


[WindowTrial](../STLC3/WindowTrial.lean)、[TrialComponent](../STLC3/TrialComponent.lean)、[TrialSearch](../STLC3/TrialSearch.lean)。检验原场参数、测试图与导数、区间端点和峰值的可定义性，追加两个标量参数表达所选时间中心和价格。联合选择临界位置时没有把测试图的导数放入控制族。

[CriticalMenu](../STLC3/CriticalMenu.lean)、[TrialSlide](../STLC3/TrialSlide.lean)、[WindowLaw](../STLC3/WindowLaw.lean)。`Comparison.Field.window` 先给出有限菜单，再对任意 `Trial` 和下界函数 d 证明 `Outcome`。输入 `Valid` 要求相对测试图的解析族表示、d 为正、水平驱动非负且竖直余量至少为 d。结果为至多三段，中央段有质量下界，两端为常系数段。半径滤子为固定的 `tiny`，是 `prop:window` 用于后续反证的版本，没有声称此处已证明原命题对所有充分小半径的陈述。


[VerticalMass](../STLC3/VerticalMass.lean)、[MassComparison](../STLC3/MassComparison.lean)、[MassRemoval](../STLC3/MassRemoval.lean)、[MassMotion](../STLC3/MassMotion.lean)。对应 `eq:remove`。在单位时间上将附加非负竖直速度积分为 d，控制全程偏差的最大值。用系数上界与系统的共同 Lipschitz 常数消去这一最大值，得到相对 d 任意小的端点误差。方程只需在闭区间内具有相对导数。实际端点通过 `Motion.derivative`、`Motion.start_eq` 与此前构造的解析控制流相连。

[ProfileDuo](../STLC3/ProfileDuo.lean)、[ProfileCapacity](../STLC3/ProfileCapacity.lean)。对应短路中两个场的 `eq:profiles`。W 在零点静止，E 可快可慢。将时长和两个振幅并入紧参数，核对 `Formula.test` 与带上限的实际运动等价、扰动起点后的控制界，以及在每个时间的速度恒等式。`factor` 包括起点范数为零的情况。


[ProfileHit](../STLC3/ProfileHit.lean)、[ProfileJoin](../STLC3/ProfileJoin.lean)。`Hit` 记录真实运动以及端点相对竖直位移的误差。用 `Bound.change` 逐段在实际起点重放，控制前一段的误差放大。中央段的位移下界在首尾无论有无运动都保留。

[ProfileChart](../STLC3/ProfileChart.lean)、[ProfileLocal](../STLC3/ProfileLocal.lean)、[ProfilePiece](../STLC3/ProfilePiece.lean)、[ProfileTravel](../STLC3/ProfileTravel.lean)。检验参考方程沿坐标变换的导数分解。`ChartAt` 仅要求时间、高度两列有共同尺度，第一场独立缩放。局部误差乘以该共同尺度。变时到单位区间，依次接到 `Motion.Remove.motion` 与三段重放估计。

[ProfileLifted](../STLC3/ProfileLifted.lean)、[ShortMenu](../STLC3/ShortMenu.lean)、[ShortGain](../STLC3/ShortGain.lean)、[ShortConflict](../STLC3/ShortConflict.lean)。`Comparison.Field.menu` 对固定场族给出 `Pieces`，适用于其任意合法试验与坐标变换。`Short` 表述 `eq:su` 在选定半径滤子上的结论，`Along` 检验原弧和价格，`Short.conflict` 据此排除 `ArcFlow.Protected`。这里只把通用估计和选单连接起来，快慢场和双慢场仍各需构造相应的坐标变换与试验。


[Elapsed](../STLC3/Elapsed.lean)、[StraightAtlas](../STLC3/StraightAtlas.lean)。补出 `Channel` 一般性假设之外需要的单位速度性质。用到达固定横截面的负时间作纵向坐标。导数沿快场恒为一，原点竖直导数为零。保持横向第一积分，得到覆盖两侧的 `Atlas.Straight`。

[RelativeRadius](../STLC3/RelativeRadius.lean)、[FastModel](../STLC3/FastModel.lean)、[FastGraph](../STLC3/FastGraph.lean)、[FastMargins](../STLC3/FastMargins.lean)。`prop:shortfs` 使用 b=|A(T)|+T，在 T(1+s) 处表示曲线和余量。证明 Puiseux 展开在半径相对扰动下的解析单位因子，核验测试图的两个导数、L/b 和 D/T 恒等式，取下界 D(T)/(2T)。

[FastBound](../STLC3/FastBound.lean)、[FastUniform](../STLC3/FastUniform.lean)、[FastPack](../STLC3/FastPack.lean)、[FastValid](../STLC3/FastValid.lean)。横向分量沿快轴恒零或从 k 阶开始时，分别用零邻域或 b^k=O(T)，再用 Lipschitz 界离开快轴。在原坐标全盒上证明三个商有界，用 `Bulk.normalize` 得到统一的解析表示，完成 `Comparison.Valid` 的输入验证。


[FastInverse](../STLC3/FastInverse.lean)、[FastCapacity](../STLC3/FastCapacity.lean)、[FastDifferential](../STLC3/FastDifferential.lean)、[FastEmbedding](../STLC3/FastEmbedding.lean)。把 (t,Z,X) 映至原流盒 (bX,T(1+t),TZ) 再作坐标逆变换。核验快场方向、慢场方向、时间和高度列，以及 b 由起点范数控制的统一界。

[FastAlong](../STLC3/FastAlong.lean)、[FastBarrier](../STLC3/FastBarrier.lean)、[FastReduction](../STLC3/FastReduction.lean)。验证 `prop:shortfs` 在 `eq:exins` 处所需的反证结论，允许正则化后的参数和价格由原弧给定。`Short.stop` 先给出固定盒、固定慢场的菜单，再排除所有符合局部尺度的冲突。有限合并后 `Scene.only_slow` 在早先各项排除成立且非同向时给出双慢场冲突。


[SlowGround](../STLC3/SlowGround.lean)、[SlowCross](../STLC3/SlowCross.lean)、[SlowVisible](../STLC3/SlowVisible.lean)、[GroundVisit](../STLC3/GroundVisit.lean)。`prop:shortss` 应用于实际访问弧时，利用已证的接触估计排除任意解析切向修正后的纯竖直首项。选正交修正并用投影面积，得到每个场沿弧的完整速度阶 k 和横向余项阶 l，满足 n ≤ k ≤ l，其中 n 为弧的阶。

[SlowMixture](../STLC3/SlowMixture.lean)、[SlowOrderPair](../STLC3/SlowOrderPair.lean)、[SlowCancel](../STLC3/SlowCancel.lean)。按横向阶和首项大小选定有序对。若另一场的完整速度阶更低，改用 (4u+v)/5 作第一场，保留相反的横向首项。在弧上证明第二场减去第一场的某个解析倍数后具有至少 l 阶。

[SlowVolume](../STLC3/SlowVolume.lean)、[SlowProject](../STLC3/SlowProject.lean)、[ImplicitColumns](../STLC3/ImplicitColumns.lean)、[SlowChord](../STLC3/SlowChord.lean)。建立随坐标变化的三列行列式求解及其可定义性、局部解析性。归一化弧参数差商的零点值为 n 倍首项，允许保留原解析参数。


[SlowTube](../STLC3/SlowTube.lean)、[TubeShift](../STLC3/TubeShift.lean)、[TubeChord](../STLC3/TubeChord.lean)、[TubeGraph](../STLC3/TubeGraph.lean)。对应 `eq:psi` 和 `eq:ucontrols` 在比较原理中的用途。令 m=s^l，以沿弧标量方程的流为参考，证明整盒离参考点之差为 m 乘解析函数。将参考弧参数的相对修正写成 s^(l−n)y 后，用三列隐式方程直接求 (y,X,Z)，得到联合解析图。零点处所需行列式等于横向首项的有向面积。

[TubeSpeed](../STLC3/TubeSpeed.lean)、[TubePush](../STLC3/TubePush.lean)、[TubeProject](../STLC3/TubeProject.lean)。对应 `eq:cols` 及第二场的一致估计。用差商延拓消去等式到整盒。第一场除以 s^k，横向两列除以 s^l 后行列式在零点非零。`Tube.representation` 给出三个变换系数的共同解析表示，供 `Comparison.Region` 使用。


[SlowModel](../STLC3/SlowModel.lean)、[SlowTrial](../STLC3/SlowTrial.lean)、[TubeRegion](../STLC3/TubeRegion.lean)、[TubeMatch](../STLC3/TubeMatch.lean)。把初始点和两条已缩放平移向量作为固定场族的参数。因此场族与给定弧、阶数、价格无关。对实际解析图的试验，核验切向与竖向系数的相对图邻域以及 `Duo.Embeds` 的所有列。

[TubeOrientation](../STLC3/TubeOrientation.lean)、[TubeArc](../STLC3/TubeArc.lean)、[TubeTangent](../STLC3/TubeTangent.lean)、[TubeMargin](../STLC3/TubeMargin.lean)。对应 `prop:shortss` 第三步。用行列式异号得 L>0，用法向投影和相对半径价格界得 D≥c·price(s)/(4s^l)。传回物理尺度后 `Comparison.Along` 的常数可取 8/c。

[TubeBarrier](../STLC3/TubeBarrier.lean)、[CommonTurn](../STLC3/CommonTurn.lean)、[TurnSources](../STLC3/TurnSources.lean)。把双慢场比较接回 `eq:exins`。对全部有限对和两种混合选择取并集，再与快慢场选单及单独慢流合并。正反两向同时收集初始集并应用 `Scene.forced`。`Hierarchy.Family.turning` 在原 STLC 假设及整球界失败时，对任意规定的树、价格倍率和插入预算 k≥2，给出一个方向的原始优化族及全词统一符号 `Common`。这是 `prop:cross` 的同向部分，交点数界仍需另证。


[WordClock](../STLC3/WordClock.lean)、[WordWalk](../STLC3/WordWalk.lean)、[WalkAvoid](../STLC3/WalkAvoid.lean)。用每一位置实际花费的时间定义整条连续路径，证明正经过时间上的每个截断都有 `Plan.Slice`，因而避开切口且满足原高度约束。同一时刻涉及的所有零时长位置只计一次。

[Interlace](../STLC3/Interlace.lean)、[WalkSides](../STLC3/WalkSides.lean)、[CrossCoords](../STLC3/CrossCoords.lean)、[CrossLine](../STLC3/CrossLine.lean)。用两个解析坐标的乘积和单侧连续归纳替代角度提升。任意一对零点水平在原点的水平微分若线性无关，则第二坐标的两个相继零点之间必有第一坐标的零点。切换点左右由各自所在的活跃区间给出符号。

[CrossBasis](../STLC3/CrossBasis.lean)、[CrossCut](../STLC3/CrossCut.lean)、[CountZeros](../STLC3/CountZeros.lean)、[FourCrossings](../STLC3/FourCrossings.lean)。正经过时间上，切口延拓的零点至多一个。任选一条同时横截切口与目标的直线，按交错性，它有至多两个零点。再交错一次，目标在正经过时间至多三个零点，含起点至多四个。`Scene.four_crossings` 适用于 `eq:sectorlist` 所需的任意固定解析标量函数，其零点微分须非零且消灭竖直方向。


[GraphSelection](../STLC3/GraphSelection.lean)、[GraphDirection](../STLC3/GraphDirection.lean)、[GraphUniform](../STLC3/GraphUniform.lean)。用可定义选择跟踪穿越失败的位置。对任意固定的可定义函数 g，只在 p>0 上考察 q=g(p)，不对 g 在原点的导数作要求。式中 p,q 是在原点具有独立水平微分的解析坐标。

[WalkRise](../STLC3/WalkRise.lean)、[GraphCrossings](../STLC3/GraphCrossings.lean)、[PowerCrossing](../STLC3/PowerCrossing.lean)。`Scene.graph_rises` 证明同一正坐标区间上严格的单向穿越。`Scene.graph_crossings` 给出四次上界，允许起点。`Scene.all_powers` 对应第 18 节的幂次比较，全部正有理幂和所有比较常数共用同一符号，参数阈值可以在选定常数后取得。


### 第 13 节，固定参数的换坐标与拉回

[RelatedFields](../STLC3/RelatedFields.lean) 和 [TerminalBracket](../STLC3/TerminalBracket.lean) 从 Mathlib 的 `VectorField.fderiv_apply_lieBracket` 得到李括号的坐标变换法则。`Family.related_cross` 将 `Hinge.Data.cross` 识别为任意共同坐标系中两场括号的终端配对，按两个时长系数相乘。约定为 DW V − DV W。

[AfterColumn](../STLC3/AfterColumn.lean)、[SuffixField](../STLC3/SuffixField.lean)、[EnterField](../STLC3/EnterField.lean)。`Visit.after_part`、`suffix_part`、`suffix_column` 分别处理截至第 i 段末的前缀、推到终点的径向导数以及归一化竖向量。原系统的有符号解析流在时段首尾给出同一个终点场。

[PackSpatial](../STLC3/PackSpatial.lean)、[PackShift](../STLC3/PackShift.lean)、[FrozenVelocity](../STLC3/FrozenVelocity.lean)、[ScaledFlow](../STLC3/ScaledFlow.lean)、[TimeShift](../STLC3/TimeShift.lean)。对共用固定邻域的解析族，`Rescaled.flow` 用反向原流沿缩放解的导数为零证明精确的流等式。`Shift` 保持时长和初值独立，利用空间导数在零时长等于恒等、可逆元开性和求逆解析性，证明 `Shift.pull_relates` 和 `Shift.pull_deriv`。当时长趋于零，拉回场的值及一阶空间微分与原场有相同极限。

[ScaledPair](../STLC3/ScaledPair.lean)、[ScaledEntry](../STLC3/ScaledEntry.lean)、[ScaledJet](../STLC3/ScaledJet.lean)、[Intervening](../STLC3/Intervening.lean)。逐段施加相同的空间坐标，用 `Shift.next` 拼接各段时钟。保留完整词的下标。用原系统后缀流的逆识别实际入口。将中间每场拉回第一段末的共同坐标，证明各项 `speed / d` 趋于零，因而整个 E 项除以 M 也趋于零。

[Switch](../STLC3/Switch.lean)、[SwitchWeak](../STLC3/SwitchWeak.lean)、[BalancedSwitch](../STLC3/BalancedSwitch.lean)、[SwitchLimit](../STLC3/SwitchLimit.lean)、[Compressed](../STLC3/Compressed.lean)。用三个平面列向量的有符号子式构造竖直变分。由 `Switch.weak` 得到 `ScaledPair.compressed`，即 variations.tex 的 `lem:compressed` 在超滤极限上的形式。任一有序对的有限子集，如每对的极限括号配对严格为正，基数至多三。极限由 `bracket_limit` 识别，共用竖向尺度 M 和固定竖向场，时间尺度可逐段不同。

[PackMatrix](../STLC3/PackMatrix.lean)、[ScaleMatrix](../STLC3/ScaleMatrix.lean)、[EntryAngle](../STLC3/EntryAngle.lean)。`pack_matrix` 允许无界的变换矩阵，通过有限维分量与 Noether 截断从固定盒上场有界得到统一解析族。`Rescaled.of_affine` 适用于固定解析坐标中的仿射缩放。实际端点的行列式乘积有正下界、协向量和水平参数导数有界时，`comparable_of_bounds` 给出第 13 节计数所需的极限。

### 附录 ordered.tex 的高阶估计

[IntegratedShift](../STLC3/IntegratedShift.lean)、[ChainInterpolation](../STLC3/ChainInterpolation.lean)、[ChainMaximum](../STLC3/ChainMaximum.lean)、[ChainSigns](../STLC3/ChainSigns.lean)。实现 `lem:polylim` 的定量形式。用归一化时钟中长度为 δ 的区间对相邻两层做插值。对每个固定 k 和正 ε，上界为 C(k,ε) 乘第一层上界与误差之和，再加 ε 乘整条链的最大值。取 ε 等于二分之一并吸收相对小的误差得到第一项。只控制第二层的任意一侧时，利用第一层的两个端点同时控制第一层的上下界，此后应用第一项，得到第二项的逆否形式。

[IntervalClock](../STLC3/IntervalClock.lean)、[ShiftWeights](../STLC3/ShiftWeights.lean)、[SpeedEstimate](../STLC3/SpeedEstimate.lean)、[AbsoluteChain](../STLC3/AbsoluteChain.lean)。`of_absolute` 从实值绝对连续链和 a.e. 微分误差控制得到积分不等式。`normal_clock` 允许时钟停顿。`estimates` 对所有正的总积分 A ≤ C 给出统一常数和相对误差阈值，使用从零开始的编号和权重 A^i，标量估计可逐坐标应用。

[IntervalSeries](../STLC3/IntervalSeries.lean)、[Chord](../STLC3/Chord.lean)、[DirectionTest](../STLC3/DirectionTest.lean)、[ChordCount](../STLC3/ChordCount.lean)、[DirectionDrift](../STLC3/DirectionDrift.lean)。用 `Series` 表示按顺序排列、允许共端点的区间。`Hits s n P` 表示任取 n 个这样的区间，总有一个满足 P。由单位向量弦长的内积恒等式得到方向明显改变时的投影增量，用有界投影之差控制坏区间的数目。

[DirectionStep](../STLC3/DirectionStep.lean)、[DirectionProject](../STLC3/DirectionProject.lean)、[DirectionLadder](../STLC3/DirectionLadder.lean)、[DirectionIntegral](../STLC3/DirectionIntegral.lean)、[DirectionRate](../STLC3/DirectionRate.lean)。把绝对连续向量链的 a.e. 误差估计积分，固定高一层方向后控制低一层的可见点和大小比较，按层投影归纳。区间数只依赖层数和方向容差。

[StackVectors](../STLC3/StackVectors.lean)、[StackedRate](../STLC3/StackedRate.lean)、[DirectionWeights](../STLC3/DirectionWeights.lean)。`Stacked.ladder` 每一步保留前面各层。`differential_count` 得到 `lem:dir` 计数所用的结论。给定链长和方向容差 δ，有统一的 n，对任意正阈值系数 ε 和移位系数积分上界 C，当误差系数的积分足够小时，任何 n 个有序区间中必有一个同时满足 `Close` 和 `Quasi`。这里直接控制坏区间数，未另证闭区间剖分的表述。


### 第 14 节的区间计数

[BlockIntervals](../STLC3/BlockIntervals.lean)、[RecordIntervals](../STLC3/RecordIntervals.lean)、[ClassifyIntervals](../STLC3/ClassifyIntervals.lean)。`records` 以二分法选出正向或反向的记录块，最大值比较包括所有中间位置。针对 `Dsplit` 的遗传性条件，`classify` 按字母逐个分组。若有足够多块落在某个满足条件的区间内，保留该区间。否则把相邻块并为新块，每个新块均单独违反该条件。分组保留两端及记录性质，得到原文使用有限 Ramsey 性质所需的统一筛选。

[IntervalLetters](../STLC3/IntervalLetters.lean)、[LetterBound](../STLC3/LetterBound.lean)。在时间序中保留切换前后的两个位置。`Chained` 是对有限个闭段与切换的归纳规则，给出任意字母子集的前后相邻出现和跨越任意割的相邻对。`Contains.bound` 用逐层扩大阈值下的字母集合来控制误差累积，界为字母数乘每一步误差。所用完整块两端均为参考字母。

[ArchBounds](../STLC3/ArchBounds.lean)、[ArchCalc](../STLC3/ArchCalc.lean)。有序域中的 `Dominated` 与 `Faint` 分别对应同一超滤子上大 O 与小 o 的比较，定义允许比较双方同时为零。证明了消去、吸收和乘积估计。


[IntervalTape](../STLC3/IntervalTape.lean)、[TapeWindow](../STLC3/TapeWindow.lean)、[WindowSelection](../STLC3/WindowSelection.lean)、[WindowBounds](../STLC3/WindowBounds.lean)。`Regular` 记录沿词的低阶积分界、各字母速度变化和切换条件。`Regular.position` 得到 Porder。`Regular.select` 由记录块取得统一的 D、参考值 c 和包含未选中段的 Q。删去第一块后得到 tinyxi。`Window.seen` 给出实际字母属于 D 时的投影误差。

[IntervalSides](../STLC3/IntervalSides.lean)、[ModestLetters](../STLC3/ModestLetters.lean)、[GapEntry](../STLC3/GapEntry.lean)、[GapControl](../STLC3/GapControl.lean)。把 `EndpointEstimate` 和 `SideEstimate` 明列为与高阶微分链对接的两个输入。`Window.modest` 先同时选出所有字母的单侧控制区间，再用前两块中的切换与小速度排除第二层异常。由 `Chained.entrance` 找到相同字母的入口。经 `Window.light`、`slow_change`、`skipgap` 得到间隙质量和 S 增量的控制。`signal` 将任一点的大小比较转移到一个实际使用 D 字母的位置。高阶输入还须由实数微分链推出。


[WindowDirection](../STLC3/WindowDirection.lean)、[LongerGap](../STLC3/LongerGap.lean)、[GapCost](../STLC3/GapCost.lean)、[RecordBound](../STLC3/RecordBound.lean)、[TapeReverse](../STLC3/TapeReverse.lean)。`Window.lower_rise` 和 `lower_fall` 各自处理一个准单调方向。`Stretch.longer` 选择前后保留块控制 Q 和 M，`Stretch.across` 从变化界推出相邻端点范数之差为两者和的小量。用 `tolerance` 给定正的方向容差，`Stretch.conflict` 通过字母间隙和分量比较得到矛盾。`Regular.reverse` 核对反向的全部低阶条件。`Estimates.limit` 为计数组合部分。高阶分析仍需分别提供 `EndpointEstimate`、`SideEstimate`、`VariationEstimate`、`VectorEstimate`。


[DrivenChain](../STLC3/DrivenChain.lean)、[DrivenSpeed](../STLC3/DrivenSpeed.lean)、[ColumnVector](../STLC3/ColumnVector.lean)、[ColumnChain](../STLC3/ColumnChain.lean)。`Driven` 是实数区间上的绝对连续链。误差由低阶各项、移位系数乘单调上界、固定项三部分控制。`speed_bounds` 同时给出两端界和子区间的变化界，单独处理移位积分为零的情形。`driven_bundle` 将逐列的 a.e. 估计合为欧氏向量链。

[UltraValue](../STLC3/UltraValue.lean)、[UltraBounds](../STLC3/UltraBounds.lean)、[ChainSample](../STLC3/ChainSample.lean)、[SampleSpeed](../STLC3/SampleSpeed.lean)。`Scale.Value U` 是 Mathlib 的实数超积。大 O、小 o 与最终成立的实数不等式由 `dominated_iff`、`faint_iff` 对应。`interval_max` 在每个实数区间取最大点，将所有选点都满足的比较变为统一界。由此得到两端和变化估计。

[ChainChart](../STLC3/ChainChart.lean)、[ChartSpeed](../STLC3/ChartSpeed.lean)、[SampleDirection](../STLC3/SampleDirection.lean)、[HitsTransfer](../STLC3/HitsTransfer.lean)、[ChartSide](../STLC3/ChartSide.lean)。用单调且满的时钟把带切换左右侧的位置映到实数时间。物理时间相同的端点合法。计量用移位速度本身的积分乘 σ。第二层方向只需固定但足够高的阈值倍数。两个符号的巨大值会给出距离为二的单位方向。

[ChartNorm](../STLC3/ChartNorm.lean)、[ChartBundle](../STLC3/ChartBundle.lean)、[ChartQuasi](../STLC3/ChartQuasi.lean)、[ChartCount](../STLC3/ChartCount.lean)。选最小的 c 作为向量链的公共缩放尺度，用 A/c 为无穷小吸收误差。对每个阈值系数先选出方向稳定区间，在任意小系数下固定反复出现的一个区间，再逐点比较。`Tape.chart_count` 已从实数链、时钟及低阶条件推出有限块数界，四项高阶估计均在内部证明。链长编号为 d+2。尚需构造实轨道的时钟、误差上界和全部输入。


[RawChain](../STLC3/RawChain.lean)、[RawReflect](../STLC3/RawReflect.lean)、[ChainRibbon](../STLC3/ChainRibbon.lean)、[RibbonCount](../STLC3/RibbonCount.lean)。`Raw` 允许原始误差项随时间起伏，以有界性和 a.e. 微分不等式为输入。`history` 在任意实区间内取过去的上确界。`Ribbon.charts` 将单份时钟和原始高阶链转为所需的单调上界及真实区间链。`Raw.reflect` 从绝对连续积分公式和反射保测性处理反向链。`Tape.ribbon_count` 给出第 14 节计数的沿超滤子形式，输入包括 `Regular` 的低阶积分估计、保留切换两侧的位置序和一份 `Ribbon`。还须为原始轨道构造这些输入。


## 第 15 节及输运附录

[BracketSeries](../STLC3/BracketSeries.lean)、[BracketOrder](../STLC3/BracketOrder.lean)、[BracketScale](../STLC3/BracketScale.lean)。`Transport.ad` 采用 [E,V] = DV E − DE V。`common_order` 对有限个有序字母对和三个分量共同应用解析芽模的有限生成性，从二阶括号开始。`uniform_closure` 给出在选择局部坐标和时间单位之前就固定的阶数 d+2 及系数上界，适用于任意解析相关场。缩放因子为参考场时间单位的正整数次幂。`last_pairing` 处理乘上 σ 的各次幂之后的末项。

[TransportPoint](../STLC3/TransportPoint.lean)、[TransportPairing](../STLC3/TransportPairing.lean)、[TransportShift](../STLC3/TransportShift.lean)。`Point.Valid` 指 E、J、e 的前两行坐标及配对行 p 能分离向量。由此推出两种基下的分解、切换公式 `switch` 含竖直余项、`normalized` 和任意括号的 `FK`。改变参数切向量 J 和伴随导数时，G 和 a 乘相同因子，S 不变。

[CoefficientChange](../STLC3/CoefficientChange.lean)、[CovariantDerivative](../STLC3/CovariantDerivative.lean)、[TransportDerivative](../STLC3/TransportDerivative.lean)。`variation` 消去 J 的参数导数并保留 Δ 和时长变化率。`derivative` 将 G 的导数减去 a 乘第二括号配对，逐项写成恒等式。对 DE 的余项应用 `components`，直接分解 a[E,V]+c DV e，竖直系数由 p 求出。

[TransportTangent](../STLC3/TransportTangent.lean)、[TransportAlong](../STLC3/TransportAlong.lean)、[TransportCommuting](../STLC3/TransportCommuting.lean)。`jet_bracket` 通过解析场的二阶导数对称性识别所用矩阵。`Change` 与 `Along` 用实数时间导数表述基和伴随的运动方程。从这些方程得到横向系数、配对、G 和 S 的导数。`Along.commuting` 通过斜率为 −ω 的时间位移得到可交换导数，`S_invariant` 核对两种约定下 S 的时间导数相同。还须把沿段方程接入实际轨道。


[UltraNorm](../STLC3/UltraNorm.lean)、[TransportSite](../STLC3/TransportSite.lean)、[TransportIdentities](../STLC3/TransportIdentities.lean)、[TransportBounds](../STLC3/TransportBounds.lean)。沿选点比较大小时保留各精确等式。`Site.Core` 列出两种归一化都需要的界，`Marked` 进一步列出基础价格界、冻结导数和两套空间尺度的共同推论。它们都是待在实际应用中验证的局部条件。

[MarkedVelocity](../STLC3/MarkedVelocity.lean)、[MarkedPairing](../STLC3/MarkedPairing.lean)、[MarkedDerivative](../STLC3/MarkedDerivative.lean)、[MarkedShift](../STLC3/MarkedShift.lean)。分别得到横向速度、切换余项、S 的时间导数和对各阶括号配对的移位估计。`Marked.slope` 的 P 项仅除以 σ，允许任意小的正 a。

[NormalizedPairing](../STLC3/NormalizedPairing.lean)、[NormalizedShift](../STLC3/NormalizedShift.lean)。第 16 节无标记情形的局部估计。归一化后竖直分量的导数为零。无须假设 J 或参数导数的全范数有界。`Free.level_c` 先把竖直系数乘以最大时间单位，再应用 pJ 的界。

[TransportOffset](../STLC3/TransportOffset.lean)、[OffsetEstimates](../STLC3/OffsetEstimates.lean)。沿选点与固定分数两种导数下，实际速度之比在 [1/2,2] 中。所有括号使用同一移位速度。S 的导数界和链误差右端用固定分数速度。`Offset.value` 仍用选点速度。`Offset.time` 给出速度差为 O(Ta)，用来补足从正文 orderflow 的选点计算到计数所需的转换。

[AdjustedSpeed](../STLC3/AdjustedSpeed.lean)、[AdjustedCount](../STLC3/AdjustedCount.lean)。第 15 节回到固定分数时的一处补充推导。沿选点得到 |F − a′S| ≤ C(|P|+ξ) 及 a′/a = 1+o(1)。单用这个相对误差直接换回 a 会多出 |a′−a| |S|。Lean 利用更强的 |a′−a| = O(Ta)，只在计数数据的实际字母上使用 a′，其余横向系数和积分质量都不变。`Adjusted.variation` 证明对任何字母和任意子区间仍有原变化界，`Adjusted.regular` 逐条核回所有低阶条件，`Ribbon.tune` 保留原来的时间函数和整条高阶链。`adjusted_count` 直接应用既有计数定理，不改变主定理或控制轨道。

[UniformChoice](../STLC3/UniformChoice.lean)、[MeasurableChoice](../STLC3/MeasurableChoice.lean)、[UniformEstimates](../STLC3/UniformEstimates.lean)。`uniform_choice` 从每条可定义选点曲线上的常数推出统一实常数。对 1 到 2/s 之间的失败常数取上确界并选出一个超过其一半的反例点；该点上的任何成功常数 C ≤ 1/s 翻倍后控制整纤维。再用 `Rel.select` 和最终定号转回全部正小参数。`Rel.measurable` 由一维边界有限推出 Borel 可测。`Func.uniform_bound`、`uniform_small` 分别实现大 O 和小 o 的转换。

[ShiftBand](../STLC3/ShiftBand.lean)、[ShiftChoice](../STLC3/ShiftChoice.lean)。`Band.uniform` 给出同时适用于有限列、有限阶的同一个可测移位系数。约束为区间及绝对值仿射不等式。对闭可行集取下确界，不必除以可能为零的斜率或容差。

[FrozenEuler](../STLC3/FrozenEuler.lean)。`Transport.logarithmic` 从有界情形和倒数得到任意可定义实芽的对数欧拉导数极限，包括恒零情形。`euler_small` 用于分段分数的导数，`frozen` 允许相同的未必有界的冻结因子。

[SuffixDerivative](../STLC3/SuffixDerivative.lean)、[SuffixHessian](../STLC3/SuffixHessian.lean)、[StripDual](../STLC3/StripDual.lean)。对实际词的解析后缀，先从 `divided_flow` 推出初态沿当前场前进、时长减少时的一阶相消。对初态再求导并交换二阶导数，得到整个段开延拓上的伴随方程 `adjoint_eq`。

[MixedMotion](../STLC3/MixedMotion.lean)、[MotionSheet](../STLC3/MotionSheet.lean)、[SheetAlong](../STLC3/SheetAlong.lean)、[FractionSheet](../STLC3/FractionSheet.lean)。时间和参数两方向的混合导数给出状态切向量与伴随导数的演化，保留时长的对数导数。`Sheet.Solves.along` 接到第 15 节输运恒等式。`Family.segment_solves` 对整条真实正时长段的每个分数点成立。

[SheetPairing](../STLC3/SheetPairing.lean)、[SegmentSwitch](../STLC3/SegmentSwitch.lean)、[SegmentPrice](../STLC3/SegmentPrice.lean)。`common_endpoint` 与 `common_tangent` 对任意多个中间零时长段成立。`segment_price`、`segment_charge` 从段端的真实最优条件推出整段的字母价格配对和参数配对等式。`charge_small` 给出 pJ 相对于实际字母价格的小量，分数参数上一致。

[TransportCoordinates](../STLC3/TransportCoordinates.lean)、[SheetCoordinates](../STLC3/SheetCoordinates.lean)、[LinearUnits](../STLC3/LinearUnits.lean)、[CoordinateUnits](../STLC3/CoordinateUnits.lean)。解析坐标变换下状态和伴随仍满足原式，包含时空单位变换。仅假设线性变换保持竖直方向，平面行列式的公共因子在第一坐标行的比值中消去。任意阶配对在一个参数点附近的冻结因子为 c·rᵏ·t。

[SheetSelection](../STLC3/SheetSelection.lean)、[FollowCoefficient](../STLC3/FollowCoefficient.lean)、[TransverseRow](../STLC3/TransverseRow.lean)、[SheetBasis](../STLC3/SheetBasis.lean)、[FrozenSelection](../STLC3/FrozenSelection.lean)。选点曲线上直接对原参数和分数同时求导，给出配对与横向系数的导数公式。冻结常数在局部可任意大，欧拉导数仍受值本身控制。

[TransportSlot](../STLC3/TransportSlot.lean)、[SlotKnown](../STLC3/SlotKnown.lean)、[SlotFreezing](../STLC3/SlotFreezing.lean)。在同一段上固定空间、时间和伴随单位，取分数 u(s) 的任意可定义选点。实际分数的偏移是段长的小量。沿选点对任意阶括号配对及任意横向系数分别给出冻结欧拉界，包含系数恒零的情形。

[TransportSteady](../STLC3/TransportSteady.lean)、[OffsetCore](../STLC3/OffsetCore.lean)、[SlotBounds](../STLC3/SlotBounds.lean)、[SlotLevels](../STLC3/SlotLevels.lean)。仅对沿选点的参数导数使用冻结估计。固定分数上的速度变化与切换余项只需第一行的界，无须冻结导数界。由 `Slot.Bounds` 中所列的几何与价格条件推出低阶导数界及所有层共用同一速度的移位不等式。这里的几何条件仍须逐个尺度验证。

[TameStrip](../STLC3/TameStrip.lean)、[StripEstimates](../STLC3/StripEstimates.lean)、[StripBand](../STLC3/StripBand.lean)。对每个足够小参数，同时在闭分数区间及两个端点附近使用同一可定义延拓，保留分数导数。由 `OnStrip.transfer` 将选点估计推广至任意分数族。由 `TameStrip.uniform` 得到同一可定义且可测的速度。

[SlotSignals](../STLC3/SlotSignals.lean)、[SlotDifferential](../STLC3/SlotDifferential.lean)、[SlotAdmits](../STLC3/SlotAdmits.lean)。逐个实分数点在冻结的时空单位中求导，`At.Z`、`At.S`、`At.P`、`At.coefficient` 带有段长因子。对全部字母和层同时建立速度区间的可行性。

[StripUnits](../STLC3/StripUnits.lean)、[SlotData](../STLC3/SlotData.lean)、[SlotTame](../STLC3/SlotTame.lean)。用线性变换和逆变换的矩阵元、常数时空单位和紧集上的解析量构造实际分数信号的可定义延拓。矩阵及其逆可以无界。

[SlotAdjustment](../STLC3/SlotAdjustment.lean)、[SlotAll](../STLC3/SlotAll.lean)、[SlotUniform](../STLC3/SlotUniform.lean)、[SlotValues](../STLC3/SlotValues.lean)。`Slot.Checked` 汇集实际方程、待逐个尺度核实的逐点界和投影条件。`Checked.uniform` 选出高阶链速度。`Checked.adjust` 同时约束低阶配对残差和速度差。`Checked.all`、`relative`、`variation`、`flow`、`value` 推广至任意位置，包括不要求可定义的极值点。

[SlotRange](../STLC3/SlotRange.lean)、[SlotVariation](../STLC3/SlotVariation.lean)、[SlotSmooth](../STLC3/SlotSmooth.lean)。任意子段上的实中值点与最大点在超滤子下仍然保留。用时长为小量吸收最大值项，得到活动速度的相对变化、所有字母横向系数的变化以及 P、S 的子区间积分界。

[RawGlue](../STLC3/RawGlue.lean)、[RawPatch](../STLC3/RawPatch.lean)、[FiniteColumn](../STLC3/FiniteColumn.lean)。由导数原函数拼接绝对连续性。配对链要求闭段端点相合，速度与误差函数只需在开段相合。末阶截断的余项从第二层起计算，`Column.raw` 同时覆盖第 14 节需要的两个起始层。

[SlotClock](../STLC3/SlotClock.lean)、[SlotColumn](../STLC3/SlotColumn.lean)、[SlotTruncation](../STLC3/SlotTruncation.lean)、[SlotMass](../STLC3/SlotMass.lean)。在实时间轴上任意平移一段，速度 α 可积。给定共同的括号有限生成阶数和系数界 L，`Valid.column` 把移位不等式接到两条截断链，末阶项的界为 2M(d+1)L 倍的历史上界，M 为活动速度上界。`Checked.mass` 核实 σ∫α 与子段时长乘起始速度的双向界。

### 第 15–16 节，有限词的实时间拼接与标记情形的区间计数

[SegmentOrder](../STLC3/SegmentOrder.lean)、[SegmentChain](../STLC3/SegmentChain.lean)、[SegmentFraction](../STLC3/SegmentFraction.lean)。每一段的归一化时间取闭区间，段号优先的字典序在切换处保留两个位置。相邻位置的跳跃和同段的连续运动给出全区间的拼接归纳。任一超实数时间可用实时间的代表函数求值。

[TransportPortion](../STLC3/TransportPortion.lean)、[PortionJoin](../STLC3/PortionJoin.lean)、[PortionLinked](../STLC3/PortionLinked.lean)、[PortionProfile](../STLC3/PortionProfile.lean)。`Portion` 记录按字母共用的单位和逐段的轨道、协态。`Geometry` 要求已去除相邻同字母，两端的状态与协态相合，逐段的 `Checked` 估计、统一截断和总时长趋零。将相容的闭段信号拼为一个函数，其余只在开段取值。

[PortionRaw](../STLC3/PortionRaw.lean)、[PortionRibbon](../STLC3/PortionRibbon.lean)、[PortionLow](../STLC3/PortionLow.lean)、[PortionMass](../STLC3/PortionMass.lean)、[SpreadJoin](../STLC3/SpreadJoin.lean)、[PortionSpread](../STLC3/PortionSpread.lean)、[PortionIntegral](../STLC3/PortionIntegral.lean)。任意实子区间上的两条高阶链给出 `Profile.ribbon`。低阶差分、速度积分的双边比较和逐段预算给出整段的积分与振幅界。所有拼接常数可以依赖已固定的有限词。

[PortionSwitch](../STLC3/PortionSwitch.lean)、[SwitchOrder](../STLC3/SwitchOrder.lean)、[PortionOrder](../STLC3/PortionOrder.lean)、[PortionCount](../STLC3/PortionCount.lean)。把左右场放在同一基底下比较，强估计保留最小速度的平方，推出第 14 节两个方向的下降量，弱估计用于两侧速度都有正下界的切换。`Portion.clean_count` 在所有切换都满足相应估计时排除过多首尾为参考字母且包含全部字母的循环，界只依赖字母数和截断阶。

### 第 16 节，实际二次变分与标记字母的局部界

[CycleCut](../STLC3/CycleCut.lean)、[PortionCut](../STLC3/PortionCut.lean)、[LimitedPieces](../STLC3/LimitedPieces.lean)。从有序且允许端点相接的区间中提取没有例外切换的连续子词。`crop` 保留相邻性、截断及逐段预算，界不依赖被裁下部分的长度。

[FiniteScale](../STLC3/FiniteScale.lean)、[WeakCost](../STLC3/WeakCost.lean)、[StrictCost](../STLC3/StrictCost.lean)。把有限族在超滤子上的上界和非消失下界同时实现于一个实参数，在该参数调用第 13 节的 `Realizes.weak_count` 和 `Realizes.strict_count`。各负对角项无须具有相同消失阶。严格计数允许每个切换选不同的一侧。

[LiveNeighbors](../STLC3/LiveNeighbors.lean)、[WordPortion](../STLC3/WordPortion.lean)。`Adjoins` 只略过时长恒零的位置。两边的后缀映射相同，夹在中间的时长导数贡献为零。`Drawn` 用实际原词的位置、价格组、解析坐标、时间与空间单位识别每段。价格严格递增与共同端点处的协态配对推出相邻字母不同。

[SwitchFrame](../STLC3/SwitchFrame.lean)、[SwitchBracket](../STLC3/SwitchBracket.lean)、[SwitchEdge](../STLC3/SwitchEdge.lean)、[SwitchChoice](../STLC3/SwitchChoice.lean)、[SwitchGain](../STLC3/SwitchGain.lean)。落实式 scaledvar 和 Qscaled。变分的两项时长系数按左右时间单位缩放，参数项乘价格组导数换算因子 w。按共同基底分解，水平项严格抵消，剩余方向经坐标逆映射和后缀传回原问题。二次项乘竖直缩放等于 `reward`。保留弱估计中的最大时间单位 D，供无标记情形使用。

[SwitchEvents](../STLC3/SwitchEvents.lean)、[MarkedCriterion](../STLC3/MarkedCriterion.lean)。在标记条件下 `Drawn.marked_events` 证明至多 20+3 个例外。`Hierarchy.Family.marked_criterion` 给出只依赖字母数和截断阶的上界，针对所有含全字母的闭段，允许相接，首末字母任意。仍需在后续各个几何区域构造满足条件的坐标和尺度。

### 第 16 节，无标记情形的归一化与方向链

[HorizontalRow](../STLC3/HorizontalRow.lean)、[RawNormalized](../STLC3/RawNormalized.lean)、[SlotVertical](../STLC3/SlotVertical.lean)。在每个选点把参数导数改为 dp − (dp(e)/p(e)) p，等于将论文归一化协态在该点乘回固定的 p(e)。空间行 p 保持不变。`Regular.vertical_derivative` 对常竖直场应用冻结估计，因而修正项保留各阶配对导数界。时间信号一直使用原 p，所以时间导数无需归一化后的额外项，切换两侧的时间信号连续。

[SlotLight](../STLC3/SlotLight.lean)、[SlotPayment](../STLC3/SlotPayment.lean)、[SlotAllowance](../STLC3/SlotAllowance.lean)、[PositiveSlot](../STLC3/PositiveSlot.lean)、[PositiveColumn](../STLC3/PositiveColumn.lean)。实现 unmarkflow 与 unmarkZ。对所有阶同时选取可测正移位速度。未要求整个 J 或 dp 有界，保留竖直列的 D 量级，其中 D 是最大时间单位。

[RowsDifferential](../STLC3/RowsDifferential.lean)、[RowsUniform](../STLC3/RowsUniform.lean)、[WeightedRows](../STLC3/WeightedRows.lean)、[WeightedRate](../STLC3/WeightedRate.lean)。以字母集与其带一个额外元素的副本之不交并作欧氏坐标，首层依次为 F/A、P/√T、ζ/√T。对任意变动取样时刻及任意历史界 M 证明导数余项乘 T 是 O(√T M)。`Rows.of_scale` 转为一致实数界，允许 M 为零。

[PositiveRun](../STLC3/PositiveRun.lean)、[PositiveShift](../STLC3/PositiveShift.lean)、[PositiveRows](../STLC3/PositiveRows.lean)、[PositivePortion](../STLC3/PositivePortion.lean)。由实时间的逐段导数和末项截断构造上述估计，T/σ 有界恰好控制配对误差。`Limits` 中同字母的速度极限 A 只在最终使用的固定分数处要求。

[PositiveGlue](../STLC3/PositiveGlue.lean)、[PositiveMass](../STLC3/PositiveMass.lean)、[PositiveDirection](../STLC3/PositiveDirection.lean)。保留每个字母的配对并拼接整个时间轴。采用统一实数误差系数 (T 的四次方根)/T 乘坐标数，其积分趋于零。移位速度的积分有界。第 14 节的方向引理给出 `Portion.direction_count`，区间数只依赖截断阶和指定方向精度。

[PositiveTravel](../STLC3/PositiveTravel.lean)、[RepeatedPrice](../STLC3/RepeatedPrice.lean)、[DirectionRead](../STLC3/DirectionRead.lean)、[DirectionPeak](../STLC3/DirectionPeak.lean)、[DirectionMass](../STLC3/DirectionMass.lean)、[DirectionPrice](../STLC3/DirectionPrice.lean)。在实时间取连续欧氏范数最大值，用区间覆盖返回段和分数。对任一子区间的价格差给出 O(T 倍最大值) 界。在同一价格组中，实际价格乘数严格递增。两个全循环各取一次达到最大时间单位的字母，得到 ζ 也满足同一上界。所有价格坐标和 ζ 坐标在峰值处除以 √T 及向量长度后都趋零。

[DirectionSwitch](../STLC3/DirectionSwitch.lean)、[DirectionRise](../STLC3/DirectionRise.lean)、[CycleRise](../STLC3/CycleRise.lean)、[CyclePeak](../STLC3/CyclePeak.lean)、[UnmarkedCriterion](../STLC3/UnmarkedCriterion.lean)。在实际切换两侧比较同一 jet，代入正极限系数，非例外的一步中单位方向对应坐标的正增量趋于零。用字母集的割控制循环上增量之和，因参考字母坐标等于零，与峰值处单位向量必有一个大坐标矛盾。至多三个例外与方向区间界合并得到 `Hierarchy.Family.unmarked_criterion`，量词与标记情形一致。两个局部判据仍须分别验证其几何条件才能用于全局分类。

### 第 17 节，全慢场组的统一估计

[AnalyticScale](../STLC3/AnalyticScale.lean)、[ScaleOrderAnalytic](../STLC3/ScaleOrderAnalytic.lean)。把原点解析弧的消失阶与沿正无穷小的量级比较双向对应。解析向量弧的 Euler 导数量级至多与原弧相同。用自然数良序，任意非空解析弧族都有一条量级最大的弧。

[StripOrder](../STLC3/StripOrder.lean)、[StripPowers](../STLC3/StripPowers.lean)、[StripTravel](../STLC3/StripTravel.lean)。在参数为零、分数属于 [0,1] 的各点要求联合解析。对固定分数成立的 O(M) 或 o(M) 界推广到任意移动分数，只要求 M 至少有一个参数幂作量级下界。证明在分数聚点附近减去零切片，再沿第一变量作解析除法归纳。闭区间上取分数导数的范数最大值，再用中值估计。

[VectorScale](../STLC3/VectorScale.lean)、[SegmentVariation](../STLC3/SegmentVariation.lean)、[SegmentDominance](../STLC3/SegmentDominance.lean)。沿有限条首尾相接的段传播上述估计。取一条量级最大的固定分数弧，用小量吸收得到整个组相对于任一非零起点的变化界。

[SkewIdentity](../STLC3/SkewIdentity.lean)、[SkewCalculus](../STLC3/SkewCalculus.lean)、[SkewTangent](../STLC3/SkewTangent.lean)、[SkewCurve](../STLC3/SkewCurve.lean)。对固定水平线性形式 L 取偏差 L(J)W − L(W)J，它比论文 nearline 中的余项多一个起点半径因子。直接对偏差求 Euler 导数和段内时间导数，得到 nearbracket 所需的二阶项消去。任意固定阶的迭代括号保留同一界。

[SheetDeviation](../STLC3/SheetDeviation.lean)、[DeviationRate](../STLC3/DeviationRate.lean)、[SlowMotionData](../STLC3/SlowMotionData.lean)、[SlowFlowBounds](../STLC3/SlowFlowBounds.lean)、[SlowPosition](../STLC3/SlowPosition.lean)、[SlowAxisChoice](../STLC3/SlowAxisChoice.lean)。对全慢场解析段先由位置方程与相对估计得到 q 与 J 各自的共同首项，选取 L = det(P o, P ·)，其中 o 由起点的首项确定。只需在末端估计 pJ 和实际价格。这里的 Slow 是单一价格组的输入数据，尚须由实际极值族导出。

[SlowDeviations](../STLC3/SlowDeviations.lean)、[SlowMaximum](../STLC3/SlowMaximum.lean)、[SlowPropagation](../STLC3/SlowPropagation.lean)、[SlowReference](../STLC3/SlowReference.lean)、[SlowDenominator](../STLC3/SlowDenominator.lean)。将组内偏差最大量级记作 r M。固定分数的导数估计及条带引理给出偏差沿组变化 o(r M)，价格沿组变化 o(M)。这替代了通过比较曲线 Q 传播 nearline 的步骤。若所有水平行列式均为 o(r M)，则 ξ 为 o(M)，所有字母配对为 o(M)，偏差的水平投影与协态配对都为 o(r M)，由竖直配对非零与最大量级矛盾。由共同转向符号确定参考场在全组的方向。

[ShiftedRows](../STLC3/ShiftedRows.lean)、[FirstScaleRows](../STLC3/FirstScaleRows.lean)、[TransverseNorm](../STLC3/TransverseNorm.lean)、[SlowCoordinates](../STLC3/SlowCoordinates.lean)、[SlowFirstScale](../STLC3/SlowFirstScale.lean)、[SlowUnits](../STLC3/SlowUnits.lean)、[SlowSlotBounds](../STLC3/SlowSlotBounds.lean)、[SlowSlotCheck](../STLC3/SlowSlotCheck.lean)。在选定的参考场上取横向协向量。分别检验首阶与错开时刻的行估计，得到慢场所需的标记条件、时间预算和每对位置的代价界。

[SystemClosure](../STLC3/SystemClosure.lean)、[WordClosure](../STLC3/WordClosure.lean)。先在原系统的有限顶点族上一次选定截断阶。通过解析坐标变换、线性换单位及同一字母的实际出现，将该阶用于任意长度极值词内所有段和所有移动分数。系数的有界常数允许依赖坐标，截断阶只依赖系统。

[GroupWord](../STLC3/GroupWord.lean)、[GroupSweep](../STLC3/GroupSweep.lean)、[GroupCharges](../STLC3/GroupCharges.lean)、[GroupTurning](../STLC3/GroupTurning.lean)、[SlowCriterion](../STLC3/SlowCriterion.lean)。实际极值族的每段满足几何估计。分数随参数移动时，在该分数固定处求偏导，时长导数只带来平行第二列的剪切项。原投影的转向符号与行列式下界由此传递到所有段，得到只依赖字母数与截断阶的循环上界。

[NodeLabels](../STLC3/NodeLabels.lean)、[NodeMark](../STLC3/NodeMark.lean)、[NodeCycle](../STLC3/NodeCycle.lean)、[NodeGroup](../STLC3/NodeGroup.lean)、[NodeLoaded](../STLC3/NodeLoaded.lean)、[SlowBlock](../STLC3/SlowBlock.lean)。从第 11 节的停层证据算出指定字母下标和正时长，按原顺序枚举组内所有正时长段，证明每组有 B 个覆盖整个字母表的区间。取所有可能字母表大小对应界的最大值，得到 `Hierarchy.Family.fast_letter`，从而完成第 17 节命题。它先固定系统与原字母数，对一切足够大的 B 和实际选择的任一停层节点成立。

### 第 18 节，快场轴与幂尺度

[AxisChoice](../STLC3/AxisChoice.lean)、[AxisShear](../STLC3/AxisShear.lean)、[AxisTime](../STLC3/AxisTime.lean)、[AxisExpansion](../STLC3/AxisExpansion.lean)。补齐第 6 节选坐标的次序。沿快场 E 的原点流线，以 J(E(0)) 非零的固定线性形式构造 J(E)W − J(W)E。其非零首项与 E(0) 张成真子空间。一次避开正反两系统所有顶点和所选抵消控制的这些子空间以及水平面，归一化竖向量，得到保持高度的剪切。在任一时间流盒中，轴与该流线相同，首项的横向第一坐标非零。沿轴恒为零的情形用 none，与有限阶 0 区分。

[SectorDirection](../STLC3/SectorDirection.lean)、[SectorBox](../STLC3/SectorBox.lean)、[SectorWall](../STLC3/SectorWall.lean)、[SectorFan](../STLC3/SectorFan.lean)、[SectorNearest](../STLC3/SectorNearest.lean)。取两条相互独立且横截每个快场初速的直线，比较相应线性形式的绝对值。各快场的横向导数在同一截面方向都等于 1，故比较系数直接取 2 即可。用介值定理在不穿越这些零集的整个连通集上保持最近轴的两倍界。

[NodeClock](../STLC3/NodeClock.lean)、[NodeWindow](../STLC3/NodeWindow.lean)、[NodeSectors](../STLC3/NodeSectors.lean)、[SectorView](../STLC3/SectorView.lean)、[NodeView](../STLC3/NodeView.lean)。从实际时长求整组时钟并证明严格递增。对每个测试函数应用四交点界。留一整组间隔，保证闭时间区间不共端点。固定一个无交点的整组区间，在正无穷小上有限选取固定的扇区、快场和两个符号，得到 `Node.sector`。

[ScaleCuts](../STLC3/ScaleCuts.lean)、[SectorWindow](../STLC3/SectorWindow.lean)、[SectorPower](../STLC3/SectorPower.lean)、[PowerWindowCut](../STLC3/PowerWindowCut.lean)。对正比值记录是否有界及是否有正下界。用任一固定正实阈值传播弱不等式，处理等于阈值和从两侧趋向同一实数的情形。每个有限指数表只有有限多个分类。间隔 M 组取边界，两个边界分类一致便能保留中间 M 个整组，且包括一切任意选取的中间状态。

[PowerRun](../STLC3/PowerRun.lean)。`Hierarchy.Family.forced_runs` 将各段结论接回原系统。若 STLC 且没有整球幂下界，则先得到双方固定的剪切和快场流盒族。任给双方有限幂指数表及所需连续整组数 M，所有充分大的 B、任意 K ≥ 1、正 b 和 0 < α ≤ b/2、任意 μ 及 k ≥ 2，在至少一方产生满足所有上述性质的实际极值族。这里已经内置原系统有任意多个输入和真实可测控制的 STLC。排除带快场的这些极值族仍是待证项。

[EulerSize](../STLC3/EulerSize.lean)、[SlotMagnitude](../STLC3/SlotMagnitude.lean)、[ProjectMagnitude](../STLC3/ProjectMagnitude.lean)、[BoxProjection](../STLC3/BoxProjection.lean)、[BoxPick](../STLC3/BoxPick.lean)、[FastSlot](../STLC3/FastSlot.lean)。沿解析选取的段内时间，径向导数与过零函数等阶。换投影的行列式差由同一提升协态控制。快场自身流盒中，行列式消去顺流方向，留下第一积分的径向导数。用参数选择把双向估计推广到两端点在内的任意移动时间。此处使用原参数径向导数。

[VisitUnits](../STLC3/VisitUnits.lean)、[VisitBalance](../STLC3/VisitBalance.lean)、[VisitHeight](../STLC3/VisitHeight.lean)。把协态拉回各快场自己的时间流盒，纵向分量为负的实际价格，竖向分量趋于 1。径向配对给出末端高度界，再用两个第一积分在全段内的守恒将它推广到任意时间。误差严格小于基础价格的量级，扣费项由当前字母的价格和行列式估计控制。

[TangentMagnitude](../STLC3/TangentMagnitude.lean)、[SectorRadius](../STLC3/SectorRadius.lean)、[ViewSizes](../STLC3/ViewSizes.lean)、[WindowRadius](../STLC3/WindowRadius.lean)。对任意落在所选整组区间的状态，利用两个扇区法向的行列式分解恢复平面范数。结合真实高度约束与参考纵向坐标的一阶微分，得到径向大小和状态范数的双向界。

[LeadingPrimitive](../STLC3/LeadingPrimitive.lean)、[AxisColumns](../STLC3/AxisColumns.lean)、[AxisSeparation](../STLC3/AxisSeparation.lean)、[AxisDifference](../STLC3/AxisDifference.lean)。以参考轴为自变量，直接计算另一个快场的两个第一积分。驻定条件给出导数，横截面方向的归一化保证第一个导数首项非零。逐阶积分得到 h+1 阶。若横向场沿轴全为零，两个第一积分沿参考轴恒为零。用平均微分在参考轴外精确展开。

[ArchPower](../STLC3/ArchPower.lean)、[AxisMagnitude](../STLC3/AxisMagnitude.lean)。把解析首项传到任意趋零的采样参数，统一处理有限阶和无穷阶。横向读数中竖坐标的系数是状态范数的大 O，竖向读数中相应系数趋于 1。

[AxisAbsorb](../STLC3/AxisAbsorb.lean)、[AxisBounds](../STLC3/AxisBounds.lean)、[WindowSweep](../STLC3/WindowSweep.lean)、[AxisDeterminant](../STLC3/AxisDeterminant.lean)。`Node.Window.axisdet` 对应式 `eq:axisdet`。先把参考高度 z 界为当前快场的横向大小、轴间距和基础价格的高阶余量之和。乘上消失的系数后，最后一项由付费界吸收，其余项由最近轴条件及两侧比较吸收。保留两端点和段内的所有取样，投影取带符号的参考时间和横向坐标。

[SlowTravel](../STLC3/SlowTravel.lean)、[PowerTest](../STLC3/PowerTest.lean)、[CommonPowers](../STLC3/CommonPowers.lean)、[WindowCell](../STLC3/WindowCell.lean)、[WindowInduction](../STLC3/WindowInduction.lean)、[CommonRadius](../STLC3/CommonRadius.lean)。幂比值在正有限量级时用交叉幂比较，证明分子不小于分母，径向数量级的严格变化将导致横向数量级及 Y+r^(h+1) 严格变化。快场的第一积分和慢场的初值导数分别排除这类变化。`Node.propagate` 用实际时钟逐槽归纳，包括所有公共端点，零时长槽无需施加约束。`Window.common_radius` 与 `common_width` 得出整个保留区间中任意两个移动取样的双向界。

[ViewOrder](../STLC3/ViewOrder.lean)、[ViewTests](../STLC3/ViewTests.lean)、[PowerCarrier](../STLC3/PowerCarrier.lean)、[PowerAlternatives](../STLC3/PowerAlternatives.lean)、[ClassOrders](../STLC3/ClassOrders.lean)、[SectorCases](../STLC3/SectorCases.lean)。`Stable.alternatives` 在给定有限幂表下先检查长区间条件。该条件失效时，若有正有限比值则得到公共量级和承担横向主项的字母。其余情形得到窄扇区内的逐字母分类。幂表可在应用前扩充。

### 第 19 节，快场流盒中的实际轨迹

[FrameBasis](../STLC3/FrameBasis.lean)、[BoxChart](../STLC3/BoxChart.lean)、[BoxField](../STLC3/BoxField.lean)、[BoxWord](../STLC3/BoxWord.lean)、[BoxPairing](../STLC3/BoxPairing.lean)、[BoxArea](../STLC3/BoxArea.lean)、[FastMotion](../STLC3/FastMotion.lean)、[BoxData](../STLC3/BoxData.lean)、[BoxWindow](../STLC3/BoxWindow.lean)、[FastGroup](../STLC3/FastGroup.lean)。`Window.fast_group` 在实际极小词的任一保留整组上验证 `FlowWord.Fast`。横轴使用递增流时间，横向坐标保留正负号。由流盒与局部逆的微分精确变换状态、协态、作用量和径向配对。切向量中的时长导数项平行于第二列，反射仅改变投影面积的符号。因此可对任意移动分数使用整个组的共同转向、每段的付费下界、快场面积和参考轴高度估计。

第 19 节的长区间估计见 [`FastReadings`](../STLC3/FastReadings.lean)、[`FastStrips`](../STLC3/FastStrips.lean)、[`FastElapsed`](../STLC3/FastElapsed.lean)、[`NamedScale`](../STLC3/NamedScale.lean)、[`AxisJets`](../STLC3/AxisJets.lean)、[`AxisOff`](../STLC3/AxisOff.lean)、[`GroupHeight`](../STLC3/GroupHeight.lean)、[`GroupEuler`](../STLC3/GroupEuler.lean)、[`GroupPayment`](../STLC3/GroupPayment.lean)、[`AxialPrice`](../STLC3/AxialPrice.lean)、[`GroupRepeated`](../STLC3/GroupRepeated.lean)、[`LongSizes`](../STLC3/LongSizes.lean)、[`FixedWidth`](../STLC3/FixedWidth.lean)。先在实际解析段的固定分点取横、纵坐标的最大阶，再以条带估计控制任意移动分点。轴上消失阶传给迭代括号，离轴余项由宽度和高度控制。高度估计用参考点及沿组的变化量吸收高度项。若全为快场且价格大于宽度和所有轴上阶，首分量协态在同一段两端由该字母速度和段价格确定到价格的小量。相邻端点相等将这一关系传到整个组，与重复字母的两个不同价格系数矛盾。含慢场时直接用面积下界控制价格。由此得长区间中组半径乘价格是宽度的小量，组内宽度变化同样是小量，参考面积非零且主动面积与它同号。

第 19 节两种尺度下的协态和基底见 [`FrameStretch`](../STLC3/FrameStretch.lean)、[`StretchReading`](../STLC3/StretchReading.lean)、[`FrameBounds`](../STLC3/FrameBounds.lean)、[`FastAdjoint`](../STLC3/FastAdjoint.lean)、[`AxialBounds`](../STLC3/AxialBounds.lean)、[`AxialControl`](../STLC3/AxialControl.lean)、[`DualEuler`](../STLC3/DualEuler.lean)、[`SectorGauge`](../STLC3/SectorGauge.lean)、[`GaugeReadings`](../STLC3/GaugeReadings.lean)、[`GaugeBasis`](../STLC3/GaugeBasis.lean)、[`GaugeDual`](../STLC3/GaugeDual.lean)、[`GaugeCore`](../STLC3/GaugeCore.lean)。由实际伴随方程计算轴向协态的变化率。参考段的价格界传遍相邻段，得到轴向协态及其欧拉导数均为 O(S/R)。空间单位取 (U,V,V)，每个字母的时间单位为 d，参数求导时冻结这些单位。对任意可定义段内分点，参考向量变为首基向量，参考行列式等于 −J_y/V，协态与切向量的配对及段价格分别按 1/V 和 d/V 缩放。此处 Fits 收集的尺度条件将在各情形分别验证。

第 19 节通向第 16 节次数判据的公共部分见 [`UnitJets`](../STLC3/UnitJets.lean)、[`GaugeJets`](../STLC3/GaugeJets.lean)、[`GaugeColumns`](../STLC3/GaugeColumns.lean)、[`GaugeDerivative`](../STLC3/GaugeDerivative.lean)、[`GaugeCurvature`](../STLC3/GaugeCurvature.lean)、[`GaugeRows`](../STLC3/GaugeRows.lean)、[`GaugeSpeed`](../STLC3/GaugeSpeed.lean)、[`GaugeLevels`](../STLC3/GaugeLevels.lean)、[`ShiftedBudget`](../STLC3/ShiftedBudget.lean)、[`GaugePrice`](../STLC3/GaugePrice.lean)、[`GaugeMarks`](../STLC3/GaugeMarks.lean)、[`GaugeChecked`](../STLC3/GaugeChecked.lean)、[`GaugeLimits`](../STLC3/GaugeLimits.lean)、[`BoxCriterion`](../STLC3/BoxCriterion.lean)。所有固定阶的括号导数、竖直列及主动场二阶导数在冻结的单位下有界。第一和第二行由投影面积直接计算，主动系数严格为正。移动分点处的修正项用段时长乘主动系数控制，适用于慢段。按速度是否为小量选择标记，证明切换时间系数、参数导数、各级括号及无标记时的正极限条件。scaled_criterion 对实际价格组在 Calibrated 的尺度假设下推出统一循环上界，调用原 marked_criterion 和 unmarked_criterion，闭合系数仍从原场的 Cutoff 传递。

第 19 节长区间命题见 [`LongGauge`](../STLC3/LongGauge.lean)、[`LongSpeed`](../STLC3/LongSpeed.lean)、[`LongCriterion`](../STLC3/LongCriterion.lean)。横纵坐标同取单位 H=S/max(S,maxᵢ R^{hᵢ})，慢场保持原时间单位，快场取 H。证明标记字母为慢场，慢段切向量首分量由该点局部半径控制，而快场的缩放系数趋向其原点首分量。group_limit 用场的有限型闭合关系和有限字母个数界统一选择组大小。Window.not_long 对非空的实际扇区窗口排除长区间，Stable.two_cases 只留下可比和分离两类。

第 19 节小盒结论见 [`BoxUnits`](../STLC3/BoxUnits.lean)、[`SmallBox`](../STLC3/SmallBox.lean)、[`BoxJacobian`](../STLC3/BoxJacobian.lean)、[`BoxVelocity`](../STLC3/BoxVelocity.lean)、[`BoxUniform`](../STLC3/BoxUniform.lean)、[`BoxCarrier`](../STLC3/BoxCarrier.lean)、[`SmallCriterion`](../STLC3/SmallCriterion.lean)、[`WindowDuration`](../STLC3/WindowDuration.lean)。给出按横向阶和快慢属性选取时间单位的证明，原始段时长相对所取单位均为小量时，横纵坐标变化均为相应尺度的小量。用实际状态方程和换单位后的雅可比矩阵控制所有字母的速度变化。面积下界排除快场标记，横向首项排除时间单位为小量的慢场标记。由此排除全组缩放时长均为小量的情况。Window.large_segment 将结论写回原极值族的实际段编号，允许整段窗口共用同一套可比尺度，并且不要求事先给出比例常数。

### 第 20 节，可比尺度的方程与投影面积

第 20 节第一批公共幂次估计见 [`GroupComparison`](../STLC3/GroupComparison.lean)、[`ComparableHeight`](../STLC3/ComparableHeight.lean)、[`ComparableCosts`](../STLC3/ComparableCosts.lean)、[`GroupUnits`](../STLC3/GroupUnits.lean)、[`PlaneWeight`](../STLC3/PlaneWeight.lean)、[`ViewWeights`](../STLC3/ViewWeights.lean)、[`WindowWeights`](../STLC3/WindowWeights.lean)、[`WindowGroups`](../STLC3/WindowGroups.lean)、[`WindowCosts`](../STLC3/WindowCosts.lean)、[`WindowFare`](../STLC3/WindowFare.lean)、[`FareOrder`](../STLC3/FareOrder.lean)。横向端点差的中值公式与轴上首项的下界给出段时长乘轴上阶的估计，由此吸收组内高度变化中的高度项，得到 O(S)+o(基准价格) 的高度控制。面积下界控制每个缩放价格，并推出每个缩放时长有界。用实际段解析分点取横纵坐标整数阶，在共同幂次窗口中统一选择；第 19 节保证每组有正极限时长。组间的相邻价格比为参数的固定正次幂，故缩放价格的最大量级由末组最小时间指数的字母取得，在前面所有组均为严格小量。

[`TaylorTerm`](../STLC3/TaylorTerm.lean)、[`TaylorFamily`](../STLC3/TaylorFamily.lean)、[`FaceWeights`](../STLC3/FaceWeights.lean)、[`FaceRows`](../STLC3/FaceRows.lean)、[`ScaleRow`](../STLC3/ScaleRow.lean)、[`ScaleFace`](../STLC3/ScaleFace.lean)、[`FaceDegree`](../STLC3/FaceDegree.lean)、[`Calibration`](../STLC3/Calibration.lean)、[`SignedBox`](../STLC3/SignedBox.lean)、[`CalibratedBox`](../STLC3/CalibratedBox.lean)、[`TiltedJets`](../STLC3/TiltedJets.lean)、[`TiltedDegree`](../STLC3/TiltedDegree.lean)。第 20 节的加权系数与高度校正。用解析差商逐项读出二元 Taylor 系数，按第一坐标逐行除去尺度幂，得到在每个固定平面点附近解析的延拓及正半平面上精确的角多项式。若原级数有非零项，任一非零项的总次数已统一控制角多项式的次数，因为第二权重不小于第一权重。若没有，则每个候选极限多项式都为零。由解析初值问题构造校正函数，消去承担横向运动的字母指定的整行系数，证明第 21 节所需的共振系数为零。两种坐标反射、校正后的原控制场、参考场、静止场及两个轴上分量阶数均已细化，导出三个分量在高度为零时的基本权重下界。

[`ComparableAxial`](../STLC3/ComparableAxial.lean)、[`SpatialScale`](../STLC3/SpatialScale.lean)、[`SpatialExpansion`](../STLC3/SpatialExpansion.lean)、[`HorizontalFace`](../STLC3/HorizontalFace.lean)、[`LensModel`](../STLC3/LensModel.lean)、[`ModelLetters`](../STLC3/ModelLetters.lean)、[`LensCoordinates`](../STLC3/LensCoordinates.lean)、[`LensDifferential`](../STLC3/LensDifferential.lean)、[`LensInverse`](../STLC3/LensInverse.lean)。第 20 节在比较尺度下由真实协态方程、横向导数界与区间最大值估计导出轴向协态的初始上界。建立三维解析缩放，允许高度采用 $s^{L-t}$，其中 $s^t$ 是最大时间因子，$s^L$ 是待选的共同尺度。在 $t>0$ 时只要求归一化高度极限为零，$t=0$ 时允许任意有界极限。证明正时间权重的向量场极限公式、参考与承担横向运动的字母系数、慢字母非退化性、零高度处的极限公式。校正坐标的正反映射、微分、对实际控制场的推前推回及协态所需的两个逆变换方向均已闭合。

[`StripTail`](../STLC3/StripTail.lean)、[`TaylorStrip`](../STLC3/TaylorStrip.lean)、[`TaylorValues`](../STLC3/TaylorValues.lean)、[`SheetTriples`](../STLC3/SheetTriples.lean)、[`LensSheet`](../STLC3/LensSheet.lean)、[`LensPrice`](../STLC3/LensPrice.lean)、[`SheetEuler`](../STLC3/SheetEuler.lean)、[`SheetHeight`](../STLC3/SheetHeight.lean)、[`WindowReadings`](../STLC3/WindowReadings.lean)、[`WindowMagnitude`](../STLC3/WindowMagnitude.lean)、[`WindowNormalization`](../STLC3/WindowNormalization.lean)、[`SheetScales`](../STLC3/SheetScales.lean)、[`NormalStrips`](../STLC3/NormalStrips.lean)、[`LimitTime`](../STLC3/LimitTime.lean)。第 20 节在原段编号上读出坐标、协态、Euler 配对与价格。固定分数的解析阶数上界给出全闭段上逐点的双变量解析除法，包含两个切换端。取价格幂、实际场非零单项式的幂、两项缩放水平协态的共同最小阶，证明至少一项达到。此处保留仅由协态达到的情形，需在第 21 节用极限方程向两个方向传播零协态排除。由 Euler 配对相对于实际段价为高阶及竖直协态的非退化，直接推出归一化高度有界，最大时间因子趋零时该高度趋零。对整窗每个实际段完成解析归一化，证明所有位置的极限时长非负，正时长必来自实际使用且时间权重为正的字母，每个充分循环的整组至少有一段极限时长为正。

[`SpatialDiagonal`](../STLC3/SpatialDiagonal.lean)、[`ModelEquation`](../STLC3/ModelEquation.lean)、[`ScaledRow3`](../STLC3/ScaledRow3.lean)、[`ScaledDirections`](../STLC3/ScaledDirections.lean)、[`ActualDirections`](../STLC3/ActualDirections.lean)、[`ScaledTransport`](../STLC3/ScaledTransport.lean)、[`LimitDirections`](../STLC3/LimitDirections.lean)、[`LimitMotion`](../STLC3/LimitMotion.lean)、[`LimitPrice`](../STLC3/LimitPrice.lean)、[`LimitEuler`](../STLC3/LimitEuler.lean)、[`LimitLinks`](../STLC3/LimitLinks.lean)、[`LimitConstraints`](../STLC3/LimitConstraints.lean)。第 20 节的真实极限运动。证明两组对角伸缩下向量场和空间导数的等式，进而对每个原段的状态、测试任意方向的协态以及价格配对逐项取限。闭区间上运动和协态方程成立，零极限时长也包括在内，跨越原零时长位置的端点相接。最大时间因子为一时证明 Euler 约束；在每个使用位置，配对为零等价于相应缩放价格为高阶量，特别是在末组之前配对为零。

[`SignedSweep`](../STLC3/SignedSweep.lean)、[`RecordSweep`](../STLC3/RecordSweep.lean)、[`WindowSense`](../STLC3/WindowSense.lean)、[`ScaledSweep`](../STLC3/ScaledSweep.lean)、[`PositiveWind`](../STLC3/PositiveWind.lean)。第 20 节的角向行列式。在整窗上统一选取坐标反射，由真实投影面积符号得到一致正向；快场以轴行列式估计保留下界，慢场以横向首项非零排除极限相切。对任意正时间权重的实际使用段及每个固定段内位置，已证明极限平面速度相对于加权径向向量的行列式严格为正，包含两个端点。

[`LensFocus`](../STLC3/LensFocus.lean)、[`FocusRescaled`](../STLC3/FocusRescaled.lean)、[`LensVertical`](../STLC3/LensVertical.lean)、[`SegmentFocus`](../STLC3/SegmentFocus.lean)、[`FocusRadial`](../STLC3/FocusRadial.lean)、[`FocusColumn`](../STLC3/FocusColumn.lean)、[`FocusDual`](../STLC3/FocusDual.lean)、[`ComparableBlowup`](../STLC3/ComparableBlowup.lean)、[`LinkedPieces`](../STLC3/LinkedPieces.lean)、[`WindowJump`](../STLC3/WindowJump.lean)、[`JumpPair`](../STLC3/JumpPair.lean)、[`JumpComparable`](../STLC3/JumpComparable.lean)、[`JumpExceptions`](../STLC3/JumpExceptions.lean)。第 20 节的压缩切换。用前一段真实末点作为局部坐标中心，在三维坐标中验证场的解析性和缩放等式，给出竖直方向、径向投影、末点协态以及速度和导数极限。证明零极限时长的段保持状态和协态不动，再在原编号上对任意两个相邻的正极限时长段实例化压缩引理。整窗末组以前，括号配对严格为正的切换源位置至多三个。仍保留中间各原段，包括零极限时长段的价格等式。

### 第 21 节，角向排序与可比区间长度界

[`AngularMode`](../STLC3/AngularMode.lean)、[`ModeDilation`](../STLC3/ModeDilation.lean)、[`AngularTravel`](../STLC3/AngularTravel.lean)、[`AngularMoment`](../STLC3/AngularMoment.lean)、[`ScalarDynamics`](../STLC3/ScalarDynamics.lean)、[`ModePolynomials`](../STLC3/ModePolynomials.lean)、[`ModeDifference`](../STLC3/ModeDifference.lean)、[`ModeBracket`](../STLC3/ModeBracket.lean)、[`ScalarPiece`](../STLC3/ScalarPiece.lean)、[`WindowModes`](../STLC3/WindowModes.lean)、[`ModeDegrees`](../STLC3/ModeDegrees.lean)。第 21 节的标量化。由角向行列式为正、真实极限协态方程与加权齐次性推出角变量严格递增、约化协态方程以及所有使用位置的相应约束。两个模式消去公共标量后，另一标量的系数为常数。由此构造多项式差、积分因子、切换导数和三元行列式，给出与系数及高度权重无关的次数控制。将切换时刻括号配对的符号传给相应多项式，保留原三处例外。

[`ClearRoots`](../STLC3/ClearRoots.lean)、[`ModeCuts`](../STLC3/ModeCuts.lean)、[`ModeTrail`](../STLC3/ModeTrail.lean)、[`ScalarTrail`](../STLC3/ScalarTrail.lean)、[`ModeContact`](../STLC3/ModeContact.lean)、[`ModeOrder`](../STLC3/ModeOrder.lean)、[`ModeBridge`](../STLC3/ModeBridge.lean)、[`SpacedBlocks`](../STLC3/SpacedBlocks.lean)、[`WindowAngle`](../STLC3/WindowAngle.lean)、[`WindowSpan`](../STLC3/WindowSpan.lean)、[`RegularBand`](../STLC3/RegularBand.lean) 证明第 21 节的统一分割与相邻严格切换的排序。六类多项式的零点总数按图册、标签数和水平面泰勒项的次数控制。正时长片段上用积分因子比较任意第二个约束，等号可传递，严格符号决定另一端的差。三元行列式固定符号给出中间两种有效模式的排序值相等，以及两侧严格变化方向相同。角度顺序沿原索引成立，零时长处保持读数。用相隔一组的子窗口避开例外点与零点，得到任意给定组数的正则区间。

[`BandRoutes`](../STLC3/BandRoutes.lean)、[`BandRelay`](../STLC3/BandRelay.lean)、[`BandTrail`](../STLC3/BandTrail.lean)、[`BandChange`](../STLC3/BandChange.lean)、[`BandCount`](../STLC3/BandCount.lean)、[`BandFirst`](../STLC3/BandFirst.lean)、[`SingleMode`](../STLC3/SingleMode.lean)、[`SingleTests`](../STLC3/SingleTests.lean)、[`ModeResonance`](../STLC3/ModeResonance.lean)、[`BandReference`](../STLC3/BandReference.lean)、[`BandZero`](../STLC3/BandZero.lean) 在正则区间内按原切换索引归纳，合并等号切换并按标签数限制严格切换。连续三组上同一模式控制全部正时长片段时，首尾两组各用一次参考或载体标签，夹住中间正时长段。即使标签本身时长为零，其约束也在三组上处处成立。对两式消元后在闭区间上求导，逐项使用载体的非共振性，得到约化协态为零，再用欧拉关系得到高度为零。由每个标签的一次使用推出全部高度多项式恒零。

[`FlatDerivative`](../STLC3/FlatDerivative.lean)、[`FlatAdjoint`](../STLC3/FlatAdjoint.lean)、[`FlatWindow`](../STLC3/FlatWindow.lean)、[`ComparableBound`](../STLC3/ComparableBound.lean) 完成第 21 节及可比情形。高度多项式为零时极限场在水平面方向有三角形导数，先证明第二个协态分量不变，再保持第一分量为零。这个论证只用协态方程，覆盖末组有价格的片段。跨组传递后可逐一排除价格、泰勒项、水平协态三种取到归一化尺度的可能。因而任一可比窗口的组数严格小于固定图册的 `Fan.comparableBound`，与优化参数、权重和切换次数无关。合并长驻留排除，足够长的稳定窗口只余 `SeparatedPowers`。

### 第 22 节，分离幂次与被动段

第 22 节的分段方程见 [`ScaleSame`](../STLC3/ScaleSame.lean)、[`ScaleSwing`](../STLC3/ScaleSwing.lean)、[`ArcRate`](../STLC3/ArcRate.lean)、[`ArcLinear`](../STLC3/ArcLinear.lean)、[`ArcControl`](../STLC3/ArcControl.lean)、[`ArcEnds`](../STLC3/ArcEnds.lean)、[`SpotData`](../STLC3/SpotData.lean)、[`ScaleLeading`](../STLC3/ScaleLeading.lean)、[`SpotEstimates`](../STLC3/SpotEstimates.lean)、[`SpotAxes`](../STLC3/SpotAxes.lean)、[`SectorLeg`](../STLC3/SectorLeg.lean)、[`ActualLeg`](../STLC3/ActualLeg.lean)、[`ActualMotion`](../STLC3/ActualMotion.lean)、[`ActualBasic`](../STLC3/ActualBasic.lean)。证明解析分段在所有固定实分数上的速度量级可以控制任意两点的位移，并给出耦合坐标的吸收估计。将真实正时长段写成带符号、校正高度的坐标，保留协态、价格、欧拉配对、投影面积和相邻段端点等式。由分离幂次条件推出基本正性与量级。

第 22 节三类运动见 [`ArcSpeed`](../STLC3/ArcSpeed.lean)、[`SmallTail`](../STLC3/SmallTail.lean)、[`HorizontalSpeed`](../STLC3/HorizontalSpeed.lean)、[`VerticalSpeed`](../STLC3/VerticalSpeed.lean)、[`SlowPrice`](../STLC3/SlowPrice.lean)、[`LevelRun`](../STLC3/LevelRun.lean)、[`VerticalTime`](../STLC3/VerticalTime.lean)、[`SideRun`](../STLC3/SideRun.lean)、[`ArcDirection`](../STLC3/ArcDirection.lean)、[`VerticalTravel`](../STLC3/VerticalTravel.lean)、[`ActualCrossing`](../STLC3/ActualCrossing.lean)、[`ActualOrientation`](../STLC3/ActualOrientation.lean)、[`ActualActive`](../STLC3/ActualActive.lean)、[`ActualClasses`](../STLC3/ActualClasses.lean)、[`LiveChain`](../STLC3/LiveChain.lean)、[`MovementWindow`](../STLC3/MovementWindow.lean)。对分离幂次窗口，将实际段的行列式符号与同组参考段比较，推出统一方向。用解析分段的分数导数上界控制快竖向段的时长，再以耦合估计处理慢段。证明水平、竖向、慢段各自的速度、价格及相对位移估计，含两种时间方向。高度误差使用全词的基准价格，由真实参考段沿相连的正时长段传递，舍去两端各一组后得到内部的运动定理。

第 22 节的主导单项式见 [`MonomialFront`](../STLC3/MonomialFront.lean)、[`MonomialTie`](../STLC3/MonomialTie.lean)、[`MonomialSelection`](../STLC3/MonomialSelection.lean)、[`MonomialSupport`](../STLC3/MonomialSupport.lean)、[`MonomialWeight`](../STLC3/MonomialWeight.lean)、[`MonomialLift`](../STLC3/MonomialLift.lean)、[`MonomialDerivative`](../STLC3/MonomialDerivative.lean)、[`MonomialEuler`](../STLC3/MonomialEuler.lean)、[`MonomialReading`](../STLC3/MonomialReading.lean)、[`SpotTrace`](../STLC3/SpotTrace.lean)、[`TraceControl`](../STLC3/TraceControl.lean)、[`MonomialPool`](../STLC3/MonomialPool.lean)、[`PoolReading`](../STLC3/PoolReading.lean)、[`JointList`](../STLC3/JointList.lean)。自然数对的极小元有限，产生有限的比较幂次；幂次分离保证在整个窗口上一致选出唯一主项。由加权解析展开证明主项沿轨迹的读数和两种欧拉导数的迭代规则，并单独处理泰勒系数全零的情形。对水平和竖向时间单位统一平移指数，得到联合比较引理与校正坐标的消项等式。

第 22 节联合展开与协态高度见 [`SectorPattern`](../STLC3/SectorPattern.lean)、[`PatternHeight`](../STLC3/PatternHeight.lean)、[`SpotRoles`](../STLC3/SpotRoles.lean)、[`PatternBound`](../STLC3/PatternBound.lean)、[`PatternJets`](../STLC3/PatternJets.lean)、[`PatternDerivatives`](../STLC3/PatternDerivatives.lean)、[`PatternFormulas`](../STLC3/PatternFormulas.lean)、[`SpotReport`](../STLC3/SpotReport.lean)、[`WindowRoles`](../STLC3/WindowRoles.lean)、[`WindowReport`](../STLC3/WindowReport.lean)、[`SeparatedZone`](../STLC3/SeparatedZone.lean)、[`EulerHeight`](../STLC3/EulerHeight.lean)。将分类和主项封装为有限类型，证明去除共同偏移后 G=O(Y)、水平与竖向式（AC）以及一阶加权导数的精确系数。用覆盖全部选项的有限幂次集，在真实窗口内部得到统一的分类、方向与主项。建立有符号协态坐标、欧拉高度估计及实际价格下的配对小量。

慢段协态估计见 [`AdjointArc`](../STLC3/AdjointArc.lean)、[`AdjointProduct`](../STLC3/AdjointProduct.lean)、[`TraceGradient`](../STLC3/TraceGradient.lean)、[`PlaneGradient`](../STLC3/PlaneGradient.lean)、[`AxisGradient`](../STLC3/AxisGradient.lean)、[`SideGradient`](../STLC3/SideGradient.lean)、[`PassiveValue`](../STLC3/PassiveValue.lean)、[`PassiveRates`](../STLC3/PassiveRates.lean)、[`PassiveStep`](../STLC3/PassiveStep.lean)、[`PassiveConnection`](../STLC3/PassiveConnection.lean)、[`RestingGap`](../STLC3/RestingGap.lean)。由原协态方程给出三个方向的分段导数和两项乘积导数；把真实高度上的加权梯度分解为平面项与带坐标因子的误差。利用单独级数和价格配对得到慢段场值、梯度与协态变化率估计，并沿一组内任意长度的慢段连接传递。结论目前保留组价格误差；消去它还需估计例外切换。

第 22 节的例外计数。[`SpotUnits`](../STLC3/SpotUnits.lean)、[`UnitHeight`](../STLC3/UnitHeight.lean)、[`FrozenRates`](../STLC3/FrozenRates.lean)、[`FrozenBracket`](../STLC3/FrozenBracket.lean)、[`ActualBracket`](../STLC3/ActualBracket.lean)、[`ActualSkew`](../STLC3/ActualSkew.lean)、[`ActualTangent`](../STLC3/ActualTangent.lean)、[`SwitchPlane`](../STLC3/SwitchPlane.lean)、[`SwitchTerms`](../STLC3/SwitchTerms.lean)、[`SwitchCancellation`](../STLC3/SwitchCancellation.lean)、[`RoleArea`](../STLC3/RoleArea.lean)、[`LightSwitch`](../STLC3/LightSwitch.lean)、[`LightCount`](../STLC3/LightCount.lean)。用真实切换两侧的配对、协态与状态方向导数，校验变分的平面约束和二阶对角项。按坐标及时间单位缩放后控制括号，解出可行变分的系数，并用严格二阶计数定理证明每组至多二十个被动段与活动段相接且协态矩受组价格控制的切换。

第 22 节末的被动连接和两种转折。[`CycleCells`](../STLC3/CycleCells.lean)、[`ClearCycles`](../STLC3/ClearCycles.lean)、[`ClearGap`](../STLC3/ClearGap.lean)、[`PlanHead`](../STLC3/PlanHead.lean)、[`EntryCut`](../STLC3/EntryCut.lean)、[`SelectedTest`](../STLC3/SelectedTest.lean)、[`ScalePayment`](../STLC3/ScalePayment.lean)、[`AxisPayment`](../STLC3/AxisPayment.lean)、[`SignedUnits`](../STLC3/SignedUnits.lean)、[`FirstVariation`](../STLC3/FirstVariation.lean)、[`ChargedSpot`](../STLC3/ChargedSpot.lean)、[`TurnBalance`](../STLC3/TurnBalance.lean)、[`WeightedMoment`](../STLC3/WeightedMoment.lean)、[`TurnLower`](../STLC3/TurnLower.lean)、[`ActualTurns`](../STLC3/ActualTurns.lean)。在无例外切换的一段完整周期中证明被动连接的协态矩增量是其大小的小量。把指定位置的空位价格测试通过前后段端点映射及其微分传回实际段首。由支付等式、垂直分量的轴展开以及协态预算直接得到论文的转折尺度估计和两侧首项。负部估计单独处理慢横向场，保留了消去横向价格项后的下界。

### 第 23 节，径向与横向区间的变分

第 23 节径向区间的下界。[`InteriorOrder`](../STLC3/InteriorOrder.lean)、[`InteriorRate`](../STLC3/InteriorRate.lean)、[`RadialMoment`](../STLC3/RadialMoment.lean)、[`DualPhase`](../STLC3/DualPhase.lean)、[`RadialTravel`](../STLC3/RadialTravel.lean)、[`SlackOrder`](../STLC3/SlackOrder.lean)、[`ProfileOrder`](../STLC3/ProfileOrder.lean)、[`RadialScale`](../STLC3/RadialScale.lean)、[`RadialPath`](../STLC3/RadialPath.lean)、[`RadialPathStep`](../STLC3/RadialPathStep.lean)、[`CycleThread`](../STLC3/CycleThread.lean)、[`RadialThread`](../STLC3/RadialThread.lean)、[`RadialLower`](../STLC3/RadialLower.lean)、[`ThreadEntrance`](../STLC3/ThreadEntrance.lean)、[`ThreadExit`](../STLC3/ThreadExit.lean)、[`MiddleCycle`](../STLC3/MiddleCycle.lean)。用解析系数连续性把固定内点的导数阶估计延至端点，结合首项速度证明任意固定内点的半径足以控制段时长。协态矩的横向分量在整个径向区间上的变化由首项和价格控制，保留径向主项系数为零时的改进。选择左右相邻转折点之一，得到指定段首比较所需的负部上界。

第 23 节径向比较。[`TestLateral`](../STLC3/TestLateral.lean)、[`RoleOrder`](../STLC3/RoleOrder.lean)、[`AxisCharge`](../STLC3/AxisCharge.lean)、[`PriceInquiry`](../STLC3/PriceInquiry.lean)、[`PriceInequality`](../STLC3/PriceInequality.lean)、[`PriceGap`](../STLC3/PriceGap.lean)、[`RadialZero`](../STLC3/RadialZero.lean)、[`SpeedSpread`](../STLC3/SpeedSpread.lean)。证明横向空位测试控制协态，轴向分量对两个径向价格式的贡献可由有限场数据给出的常数估计。直接使用指定位置上的实际测试得到 `Clear.quiet`，即所有径向主系数为零。因而有非零首项时，横向次数为正且存在非零横向主系数。价格分离常数可对整个有限图册同时选取。

第 23 节横向协态。[`VerticalGradient`](../STLC3/VerticalGradient.lean)、[`VerticalMoment`](../STLC3/VerticalMoment.lean)、[`VerticalUnits`](../STLC3/VerticalUnits.lean)、[`VerticalBound`](../STLC3/VerticalBound.lean)、[`ArcCoefficients`](../STLC3/ArcCoefficients.lean)、[`StripRate`](../STLC3/StripRate.lean)、[`StripPolynomial`](../STLC3/StripPolynomial.lean)、[`SideProfile`](../STLC3/SideProfile.lean)、[`SideRates`](../STLC3/SideRates.lean)、[`SideDrive`](../STLC3/SideDrive.lean)、[`SideIntegral`](../STLC3/SideIntegral.lean)、[`VerticalIntegral`](../STLC3/VerticalIntegral.lean)。由真实协态方程、加权轴导数和高度导数给出横向段的对数导数首项。在段内固定一个参考半径，清去解析分母，直接计算单项式原函数并证明积分误差为所取尺度的小量。这一步也覆盖共同首项消失的情况，不需要除以可能为零的横向次数。

第 23 节横向区间的逐点估计与接点。[`TransverseControl`](../STLC3/TransverseControl.lean)、[`TransverseAdvance`](../STLC3/TransverseAdvance.lean)、[`TransverseGuard`](../STLC3/TransverseGuard.lean)、[`TransversePortion`](../STLC3/TransversePortion.lean)、[`UnequalHeights`](../STLC3/UnequalHeights.lean)、[`SeparateAmounts`](../STLC3/SeparateAmounts.lean)、[`JointEstimate`](../STLC3/JointEstimate.lean)、[`JointControl`](../STLC3/JointControl.lean)。从较小横向坐标一端的转折出发，沿任意长的有限横向区间归纳。跨被动连接时用两侧的协态配对直接证明上一价格项也受当前局部尺度控制。横向次数不等时必有幂次分离，相等时实际价格增长排除两侧价格项等价。得到相邻价格项之和的上界及系数相同时的小量估计。

第 23 节前缀代价与单次二阶变分。[`OffsetPrefix`](../STLC3/OffsetPrefix.lean)、[`PriceWidth`](../STLC3/PriceWidth.lean)、[`SurfaceKernel`](../STLC3/SurfaceKernel.lean)、[`PrefixDebit`](../STLC3/PrefixDebit.lean)、[`HingeRows`](../STLC3/HingeRows.lean)、[`SingleHinge`](../STLC3/SingleHinge.lean)、[`TurnTest`](../STLC3/TurnTest.lean)、[`TestEstimate`](../STLC3/TestEstimate.lean)、[`HorizontalPrefix`](../STLC3/HorizontalPrefix.lean)、[`PrefixMonotone`](../STLC3/PrefixMonotone.lean)。正、反向源点比较结合提升高度的严格余量，控制提升量与轴偏差。横向第一积分在提升前后首项相同，借助实际面积比较得到横段上的前缀代价界。另由极小化问题证明允许源点参数变化的核条件和单次变分公式，保留中间段与两种代价导数。消去趋零的行系数后，在已精确消去终点水平导数且括号及中间项满足局部界时，得到前缀代价与单次二阶不等式。

第 23 节转折点处的局部缩放、后缀微分及精确消元。[`LocalHeightScale`](../STLC3/LocalHeightScale.lean)、[`LocalTimeUnit`](../STLC3/LocalTimeUnit.lean)、[`LocalFocus`](../STLC3/LocalFocus.lean)、[`CenteredScale`](../STLC3/CenteredScale.lean)、[`CenteredBracket`](../STLC3/CenteredBracket.lean)、[`LocalPair`](../STLC3/LocalPair.lean)、[`LocalTwist`](../STLC3/LocalTwist.lean)、[`ReturnColumn`](../STLC3/ReturnColumn.lean)、[`VerticalCriterion`](../STLC3/VerticalCriterion.lean)、[`PullColumn`](../STLC3/PullColumn.lean)、[`ExactHorizontal`](../STLC3/ExactHorizontal.lean)、[`PulledVelocity`](../STLC3/PulledVelocity.lean)、[`BuildLocalPair`](../STLC3/BuildLocalPair.lean)、[`TurnTransport`](../STLC3/TurnTransport.lean)。按轨迹坐标的消失阶挑选空间与时间幂次，利用逐场首项证明局部加权泰勒条件，构造以真实首段末点为中心的缩放控制字。保留持续时间为零的位置。借助已证的缩放流、场的拉回和协态配对，证明后段速度、括号及中间和的误差界。另由后缀微分趋向恒等及协态竖直分量非零，证明局部两列消元蕴含原终点水平导数精确为零。

第 23 节的两种换向次序见 [`ClearTransport`](../STLC3/ClearTransport.lean)、[`CramerAsymptotic`](../STLC3/CramerAsymptotic.lean)、[`TurnSpeeds`](../STLC3/TurnSpeeds.lean)、[`TurnOrders`](../STLC3/TurnOrders.lean)、[`TerminalColumns`](../STLC3/TerminalColumns.lean)、[`TurnKernel`](../STLC3/TurnKernel.lean)、[`TurnLinear`](../STLC3/TurnLinear.lean)、[`TurnJacobian`](../STLC3/TurnJacobian.lean)、[`TurnBracket`](../STLC3/TurnBracket.lean)、[`PriceOrders`](../STLC3/PriceOrders.lean)、[`TurnDebit`](../STLC3/TurnDebit.lean)、[`TurnInequality`](../STLC3/TurnInequality.lean)、[`ClearContest`](../STLC3/ClearContest.lean)、[`ClearReturn`](../STLC3/ClearReturn.lean)。Clear.transport 在间隔非空时由被动段价格和单项式读数核验沿途每个有正时长的字母。solve_turn 用拉回的原末端竖向量解两个平面方程，持续时间的两个修正含有实际坐标消失阶。Report.Tij 从协态与坐标导数得出配对李括号主项。Tests.turn_lead 使用该单次变分的核不等式。Clear.contest_out、contest_in 对满足 G、R_i、L_j 均受控且尺度不超过 Y 的每一换向，给出较早一段末端前缀费用上界和舍去非负费用率后的两种换向不等式。ax、ay 分别为论文 1/α、1/β，分子是由实际价格解析弧读出的消失阶。较小的单字母尺度和进一步坐标留待第 26 节。

第 23 节末与第 24 节的 outbound 见 [`SplitAmounts`](../STLC3/SplitAmounts.lean)、[`TurnShift`](../STLC3/TurnShift.lean)、[`ExitEstimate`](../STLC3/ExitEstimate.lean)、[`ExitSigns`](../STLC3/ExitSigns.lean)、[`ExitScale`](../STLC3/ExitScale.lean)、[`TurnBounds`](../STLC3/TurnBounds.lean)、[`SplitControl`](../STLC3/SplitControl.lean)、[`ActiveAdjacent`](../STLC3/ActiveAdjacent.lean)、[`VerticalDensity`](../STLC3/VerticalDensity.lean)、[`OutwardBound`](../STLC3/OutwardBound.lean)、[`ZeroTravel`](../STLC3/ZeroTravel.lean)、[`ZeroThread`](../STLC3/ZeroThread.lean)、[`ZeroTest`](../STLC3/ZeroTest.lean)、[`ZeroOutward`](../STLC3/ZeroOutward.lean)、[`HorizontalBridge`](../STLC3/HorizontalBridge.lean)、[`UnderProducts`](../STLC3/UnderProducts.lean)、[`LaterGrowth`](../STLC3/LaterGrowth.lean)、[`ZeroSingle`](../STLC3/ZeroSingle.lean)、[`DominantAmount`](../STLC3/DominantAmount.lean)、[`ZeroInward`](../STLC3/ZeroInward.lean)。由高一阶幂次比较得到 Split。两条费用不等式可在纵向段一侧使用，局部尺度限制由运动估计自动核验。在半径增加时用纵向段的 G/Y 变化控制全段，证明 outbound。高度首项全部消失时，增加方向上径向协态在整个纵向区间保持主项，选定位置对随后径向字母的实际测试违反价格增长。减少方向每个完整纵向区间只有一个活动纵向段，跨下一径向区间费用渐近相同，轴向阶数必降。直接选择最小阶的字母，四周期即足以排除。Clear.nonzero 给出共同首项非零，进而可用 Pattern.Quiet.degree 与 exists_lateral。

### 第 24 节，排除半径增加的情形

第 24 节计数的起点见 [`ScaledStrict`](../STLC3/ScaledStrict.lean)、[`SwitchScale`](../STLC3/SwitchScale.lean)、[`ScaledSpin`](../STLC3/ScaledSpin.lean)、[`OutwardEvent`](../STLC3/OutwardEvent.lean)、[`EventNext`](../STLC3/EventNext.lean)、[`EventCount`](../STLC3/EventCount.lean)、[`CoordinateOrder`](../STLC3/CoordinateOrder.lean)、[`TransverseThread`](../STLC3/TransverseThread.lean)、[`EventDuration`](../STLC3/EventDuration.lean)、[`EventWidth`](../STLC3/EventWidth.lean)、[`CompleteThread`](../STLC3/CompleteThread.lean)。Event 只记费用可比段的末端，给出无被动间隔、下一时间单位上界、系数分别为 O(1/d)、1、O(1) 的平面抵消，以及配对对角量 O(λ*/d)。Switch.scaled_cost 对变动尺度应用原二阶变分的严格计数，Clear.event_count 给出任意统一 D 下所选时长 o(D)、D=O(d) 时的二十上界。Zone.trend 沿包含被动段的真实窗口得到坐标方向，Clear.event_duration 用稍后换向的前缀费用约束此前同组各段时长。Complete 将完整同类区间及其两端异类字母和连接记录在一起。

第 24 节的阶数与协态组合见 [`GrainOrder`](../STLC3/GrainOrder.lean)、[`WeightEquations`](../STLC3/WeightEquations.lean)、[`LogBalance`](../STLC3/LogBalance.lean)、[`EntrySigns`](../STLC3/EntrySigns.lean)、[`EndpointSigns`](../STLC3/EndpointSigns.lean)、[`BalanceEdges`](../STLC3/BalanceEdges.lean)、[`ProfileStep`](../STLC3/ProfileStep.lean)、[`RatioSigns`](../STLC3/RatioSigns.lean)、[`PositiveWeight`](../STLC3/PositiveWeight.lean)、[`SegmentBalance`](../STLC3/SegmentBalance.lean)。用实解析弧的整数阶给出价格同阶时的等式。对 (bP+aQ) 建立进、出端约束与段内增量公式。若主项在两端同阶、径向价格低阶，则在段末符号约束下可向前端传播约束，且加权协态量沿纵向段不增到低阶误差。增量低阶时，纵向价格项之差也低阶。这里用实际纵坐标比值，并对 (b=1) 与 (b>1) 分别证明非忽略项的权重正性。

第 24 节的区间计数见 [`BalancePortion`](../STLC3/BalancePortion.lean)、[`ThreadTransit`](../STLC3/ThreadTransit.lean)、[`ThreadBalance`](../STLC3/ThreadBalance.lean)、[`BoundaryBalance`](../STLC3/BoundaryBalance.lean)、[`FlatCharge`](../STLC3/FlatCharge.lean)、[`ShortVertical`](../STLC3/ShortVertical.lean)、[`BetweenEvents`](../STLC3/BetweenEvents.lean)、[`EventArray`](../STLC3/EventArray.lean)、[`EventLimit`](../STLC3/EventLimit.lean)、[`SpacedRepeat`](../STLC3/SpacedRepeat.lean)、[`EventFree`](../STLC3/EventFree.lean)。利用真实横纵转折处的二次变分限制和段内协态增量，在完整纵向区间把两端的符号约束传到每个活跃段。由纵坐标位移公式推出短时长。为得到式 outfree，直接限制彼此有横向段隔开的同标签事件：若有 44 个，取最初 21 个与最后一个的时长比较，接着在第 22 个与最后一个之间再取 21 个应用短时长估计，两次均受二次变分的 20 个上界约束。按标签抽取并在候选周期块之间留一个周期即可得到任意指定长度的无事件区间。此推论无需对同一纵向区间的所有事件另行计数。

第 24 节的径向增加情形已排除，见 [`SteadyBalance`](../STLC3/SteadyBalance.lean)、[`FreePosition`](../STLC3/FreePosition.lean)、[`FreeInterval`](../STLC3/FreeInterval.lean)、[`FreeStarts`](../STLC3/FreeStarts.lean)、[`WeakStart`](../STLC3/WeakStart.lean)、[`RadialBudget`](../STLC3/RadialBudget.lean)、[`TurnGrowth`](../STLC3/TurnGrowth.lean)、[`FreeTurns`](../STLC3/FreeTurns.lean)、[`FreeRadius`](../STLC3/FreeRadius.lean)、[`FreeTorque`](../STLC3/FreeTorque.lean)、[`RoleChain`](../STLC3/RoleChain.lean)、[`ConstantHeight`](../STLC3/ConstantHeight.lean)、[`OutwardEnd`](../STLC3/OutwardEnd.lean)、[`RadiusDirection`](../STLC3/RadiusDirection.lean)。对无事件周期，在任何主项仍控制径向价格的位置，用各接点当地的主项尺度传递纵向系数。指定段起点的控制由实际设计试验导出。用加权协态量的变化给出整个纵向区间的首尾公式，结合入口转折不等式与统一的有限价格间距得径向价格在入口严格低阶。两端约束推出 aC=0。a=0 时主项正好是纵坐标的 b 次幂，横向区间两端的 Q 估计迫使指定系数也相同，与基准系数零和存在非零系数矛盾。Zone.decreasing 仅留下第 25 节起的径向减少情形。

### 第 25 节，半径减小时的费用与排序

第 25 节选组、径向费用与接点见 [`OrderExclusion`](../STLC3/OrderExclusion.lean)、[`UnpricedGroup`](../STLC3/UnpricedGroup.lean)、[`PaidRadius`](../STLC3/PaidRadius.lean)、[`PriceSeparation`](../STLC3/PriceSeparation.lean)、[`PriceBand`](../STLC3/PriceBand.lean)、[`BandFees`](../STLC3/BandFees.lean)、[`InwardSigns`](../STLC3/InwardSigns.lean)、[`RisingPortion`](../STLC3/RisingPortion.lean)、[`BandContradiction`](../STLC3/BandContradiction.lean)、[`CostlyEnds`](../STLC3/CostlyEnds.lean)、[`InwardWindow`](../STLC3/InwardWindow.lean)、[`InwardPosition`](../STLC3/InwardPosition.lean)、[`InwardJoint`](../STLC3/InwardJoint.lean)、[`LinearJoint`](../STLC3/LinearJoint.lean)。任意预先给定的有限指数表，每个指数至多排除一组。若一处前缀费用和主项都受径向费用控制，由实际速度界反推此前各点半径同阶且主项仍受控。这样的区间若含四个完整周期，由相邻纵向段的接点限制与跨横向段的费用比较得所有纵向费用低阶，入口与出口的转折符号矛盾。因此删去头四个周期后，两种转折和每一活跃纵向点都有 R=o(G+L)。相等系数的接点两侧费用为 o(G)。当 b=1 时，所选组排除了费用与 G 同阶，系数相等。

第 25 节的纵向排序与有限分割见 [`VerticalBracket`](../STLC3/VerticalBracket.lean)、[`VerticalCramer`](../STLC3/VerticalCramer.lean)、[`VerticalKernel`](../STLC3/VerticalKernel.lean)、[`VerticalDebit`](../STLC3/VerticalDebit.lean)、[`FiniteBills`](../STLC3/FiniteBills.lean)、[`VerticalPrefix`](../STLC3/VerticalPrefix.lean)、[`VerticalOrdering`](../STLC3/VerticalOrdering.lean)、[`InOrder`](../STLC3/InOrder.lean)、[`RadiusDivision`](../STLC3/RadiusDivision.lean)、[`InwardGrid`](../STLC3/InwardGrid.lean)、[`PressureOrder`](../STLC3/PressureOrder.lean)、[`PressureGrid`](../STLC3/PressureGrid.lean)、[`HeightDrop`](../STLC3/HeightDrop.lean)。对 b>1，按两条真实纵向向量场计算归一化李括号，精确消去终端平面变化，证明带消失前缀系数的二次变分不等式。前缀上界由此前横向点的已证上界和实际各段逐项费用得到。系数在纵向区间上不增。采用等距分割：当压力给出阶数下界且后端纵向阶数为正时，有限个分点足以严格比较有界整数倍的半径阶数。允许对辅助图中的单个首项使用同一分割。

### 第 26 节，变换参考坐标与前缀替换

第 26 节首个横向字母的坐标比较见 [`PivotChart`](../STLC3/PivotChart.lean)、[`PivotDifferential`](../STLC3/PivotDifferential.lean)、[`PlanarChange`](../STLC3/PlanarChange.lean)、[`PureTrace`](../STLC3/PureTrace.lean)、[`PivotVelocity`](../STLC3/PivotVelocity.lean)、[`PivotEstimate`](../STLC3/PivotEstimate.lean)、[`PivotPlane`](../STLC3/PivotPlane.lean)、[`PivotSpeeds`](../STLC3/PivotSpeeds.lean)、[`SideRecovery`](../STLC3/SideRecovery.lean)、[`PivotOrder`](../STLC3/PivotOrder.lean)、[`PivotRoles`](../STLC3/PivotRoles.lean)、[`MatchedPlane`](../STLC3/MatchedPlane.lean)、[`MatchedHeight`](../STLC3/MatchedHeight.lean)、[`PivotCalibration`](../STLC3/PivotCalibration.lean)、[`PivotConversion`](../STLC3/PivotConversion.lean)。取同一扇区内以该字母为基准、以原纵向基准字母校准的解析图。半径乘正的常数到相对低阶，横向速度的归一化由公共截面确定。用原图零高度平面上加权导数的估计恢复新图纵向阶数、时间单位，保留三类字母。若新图高度不是 o(G)，其首项只能是纵坐标纯幂。在两个图同时满足有限幂次分离时，该尺度上两个基准纵向项均为低阶，与纯幂的纵向欧拉导数矛盾。Matched.calibrated_z 因此给出 o(G)，并由实际归一化速度恢复主项乘积。本步先以有限比较结果为前提，后续在窗口内构造。

第 26 节换图和连接的同时选取见 [`PivotTests`](../STLC3/PivotTests.lean)、[`PivotList`](../STLC3/PivotList.lean)、[`PivotSelection`](../STLC3/PivotSelection.lean)、[`MatchedWindow`](../STLC3/MatchedWindow.lean)、[`PivotRecord`](../STLC3/PivotRecord.lean)、[`PivotLow`](../STLC3/PivotLow.lean)、[`PivotArea`](../STLC3/PivotArea.lean)、[`PivotActive`](../STLC3/PivotActive.lean)、[`PivotZone`](../STLC3/PivotZone.lean)、[`PivotCycles`](../STLC3/PivotCycles.lean)、[`PivotPassage`](../STLC3/PivotPassage.lean)。Fan.pivotPowers 显式列出坐标迹线、纯幂与两个主项间的比较，先于选词固定。由第 21 节的 Stable 和 BetweenPowers 构造上述 Matched，前一整组的横向点及运动方向给出实际高度所需的 x|z|=o(y)。Record.mapped、Tested.active 和 Tested.align 在全组恢复带真实协态、付费和面积符号的 Zone。按每个横向基准最多二十个例外位置，取并集后留共同连续周期。Aligned.passage 给出首字母被拉直的完整横向区间及全组统一的单个首项。

第 26 节大半径端的首项和变分见 [`IndividualTerm`](../STLC3/IndividualTerm.lean)、[`IndividualReading`](../STLC3/IndividualReading.lean)、[`ReferencePayment`](../STLC3/ReferencePayment.lean)、[`IndividualCharge`](../STLC3/IndividualCharge.lean)、[`IndividualBracket`](../STLC3/IndividualBracket.lean)、[`IndividualTurn`](../STLC3/IndividualTurn.lean)、[`ReferenceContest`](../STLC3/ReferenceContest.lean)、[`IndividualScale`](../STLC3/IndividualScale.lean)、[`PassageTerm`](../STLC3/PassageTerm.lean)、[`LargeRadius`](../STLC3/LargeRadius.lean)。Individual 取各个纵向字母的迹线首项，恒零时约定 a=0、b=1；在共同系数非零时证明两个指数一致。基准场为常向量，配对和李括号均按此精确求值。把 ClearTransport 中的传输结论抽出相对版本，分别按两个端点自身高度使用。由原终端平面的精确消元和实际二次变分在个别首项尺度上得到式 bridgeL，含前缀账项、实际高度和两项协态估计。尺度中使用大半径端的单价替代同组价，两者同阶。

第 26 节。[`RadialTrace`](../STLC3/RadialTrace.lean)、[`NarrowMoment`](../STLC3/NarrowMoment.lean)、[`NarrowPhase`](../STLC3/NarrowPhase.lean)、[`PassiveCarry`](../STLC3/PassiveCarry.lean)、[`PassageCarry`](../STLC3/PassageCarry.lean)、[`PassageEnds`](../STLC3/PassageEnds.lean)、[`FlowOrigin`](../STLC3/FlowOrigin.lean)、[`FlowScaledArc`](../STLC3/FlowScaledArc.lean)、[`FlowScaledLocal`](../STLC3/FlowScaledLocal.lean)、[`FlowScaledCompose`](../STLC3/FlowScaledCompose.lean)、[`FlowScaledTime`](../STLC3/FlowScaledTime.lean)。在任意含个别首项和两端价格、且大半径价格为高阶的尺度上，利用活动配对及横向协态方程传递横向协态和高度，逐个通过被动段，在小半径端得到个别高度项的界和两端等式。由前缀费用控制此前所有半径，若存在更早的严格较大半径即推出所需的价格高阶性。对加权坐标中的解析模型建立真实流的局部解析表示，并在极限流显式且时间单位趋零时延拓至任意固定的缩放时刻。

第 26 节的缩放场。[`FlowPrimitive`](../STLC3/FlowPrimitive.lean)、[`FlowGroup`](../STLC3/FlowGroup.lean)、[`FlowIndices`](../STLC3/FlowIndices.lean)、[`FlowLimits`](../STLC3/FlowLimits.lean)、[`FlowHeightFace`](../STLC3/FlowHeightFace.lean)、[`FlowVertical`](../STLC3/FlowVertical.lean)、[`BridgeCoefficient`](../STLC3/BridgeCoefficient.lean)、[`BridgeZoom`](../STLC3/BridgeZoom.lean)、[`BridgeUnit`](../STLC3/BridgeUnit.lean)、[`BridgeModel`](../STLC3/BridgeModel.lean)。用水平、竖直角色确定时间幂次和极限场的前两个分量。由个别首项证明高度的最低权多项式至多只有一个单项，以显式原函数写出极限流。把该流的时间单位和高度系数同实际坐标、个别项逐一对应。

第 26 节的中间时长。[`SlotMotion`](../STLC3/SlotMotion.lean)、[`TrialData`](../STLC3/TrialData.lean)、[`TrialJoin`](../STLC3/TrialJoin.lean)、[`TrialShift`](../STLC3/TrialShift.lean)、[`TrialFlight`](../STLC3/TrialFlight.lean)、[`ScaledResponse`](../STLC3/ScaledResponse.lean)、[`TrialSolve`](../STLC3/TrialSolve.lean)、[`TrialReset`](../STLC3/TrialReset.lean)、[`TrialPrice`](../STLC3/TrialPrice.lean)、[`TrialHorizontal`](../STLC3/TrialHorizontal.lean)、[`TrialPassive`](../STLC3/TrialPassive.lean)。在有符号流的解析邻域内定义变分，证明中间各段单独改时后的真实端点与费用拼接。对水平段以末端半径的幂次指定径向位置，用解析隐函数精确求时长改变量，零变分恢复实际时长。对被动段保持原时长并传递缩放位移，两类操作均保持所需横向极限并且新增费用的缩放极限为零。

第 26 节完整径向区间的变分。[`TrialPass`](../STLC3/TrialPass.lean)、[`TrialGap`](../STLC3/TrialGap.lean)、[`TrialThread`](../STLC3/TrialThread.lean)、[`TrialBridge`](../STLC3/TrialBridge.lean)、[`FlowProfile`](../STLC3/FlowProfile.lean)、[`TrialExtension`](../STLC3/TrialExtension.lean)、[`TrialVertical`](../STLC3/TrialVertical.lean)、[`TrialLaunch`](../STLC3/TrialLaunch.lean)、[`TrialClosing`](../STLC3/TrialClosing.lean)。按实际正时长位置归纳，逐段通过所有被动连接和水平段，最后一次水平运动允许自由指定半径增量。两端竖直增量使用同一高度和横向尺度，得到入口和出口的真实流以及极限坐标公式，包括原函数差中的两个不同指数。

第 26 节原终端平面的精确恢复。[`TrialSuffix`](../STLC3/TrialSuffix.lean)、[`TrialFactor`](../STLC3/TrialFactor.lean)、[`TrialCorrection`](../STLC3/TrialCorrection.lean)、[`TrialTarget`](../STLC3/TrialTarget.lean)、[`TrialImplicit`](../STLC3/TrialImplicit.lean)、[`TrialRadialRoot`](../STLC3/TrialRadialRoot.lean)、[`TrialSideRoot`](../STLC3/TrialSideRoot.lean)、[`TrialHeightRoot`](../STLC3/TrialHeightRoot.lean)、[`TrialMatch`](../STLC3/TrialMatch.lean)。对固定后缀的终点差作解析分解，通过局部逆求出产生纯竖直终端位移的段首修正，保留其在加权坐标中的极限。依次解出末段半径、第二端竖直时长和终端高度匹配方程。记录实际零变分、解析性和极限位移函数，其中两端的原函数之差保留各自幂次。

第 26 节两端高度的二阶排序不等式（Fsort）。[`PaddedFlow`](../STLC3/PaddedFlow.lean)、[`PaddedSuffix`](../STLC3/PaddedSuffix.lean)、[`PaddedSolution`](../STLC3/PaddedSolution.lean)、[`PaddedEndpoint`](../STLC3/PaddedEndpoint.lean)、[`WordComparison`](../STLC3/WordComparison.lean)、[`WordFeasible`](../STLC3/WordFeasible.lean)、[`WordNormalized`](../STLC3/WordNormalized.lean)、[`CurvatureLimit`](../STLC3/CurvatureLimit.lean)、[`LiftVariation`](../STLC3/LiftVariation.lean)、[`PassageCurvature`](../STLC3/PassageCurvature.lean)、[`IndividualOrder`](../STLC3/IndividualOrder.lean)、[`PassageSorting`](../STLC3/PassageSorting.lean)。把解析变分拼接到真实的前后缀与时长向量，回到原始极小化问题。先固定小参数，在各自邻域检验非负时长、总时间与固定原终端平面，再将归一化费用的二阶导数传到极限并计算两端高度系数。最后以任一控制相关尺度的非忽略高度项选取整数阶；若两项均可忽略则直接给出误差界。

第 26 节前缀替换中的连续部分。[`AnalyticDegree`](../STLC3/AnalyticDegree.lean)、[`PassageEuler`](../STLC3/PassageEuler.lean)、[`PassageLower`](../STLC3/PassageLower.lean)、[`ReplaceHit`](../STLC3/ReplaceHit.lean)、[`ReplacePolynomial`](../STLC3/ReplacePolynomial.lean)、[`ReplaceInputs`](../STLC3/ReplaceInputs.lean)、[`ReplaceStroke`](../STLC3/ReplaceStroke.lean)、[`ReplaceMiddle`](../STLC3/ReplaceMiddle.lean)、[`ReplaceReference`](../STLC3/ReplaceReference.lean)、[`ReplaceDurations`](../STLC3/ReplaceDurations.lean)、[`ReplaceSuffix`](../STLC3/ReplaceSuffix.lean)、[`ReplaceCompare`](../STLC3/ReplaceCompare.lean)、[`ReplacePrefix`](../STLC3/ReplacePrefix.lean)。从实际前缀费用的径向导数推出 paylower（包括高度项低阶消失的情形）。从零横向坐标附近启动归一化流，解第二坐标命中方程，计算时长和高度的主项。用参考场的真实流完成两段精确的径向移动。把候选接回原后缀后，原平面惩罚的变化是高度尺度的小量，原始费用比较可用于任意支撑在两时隙之间的可行替换。

第 26 节前缀替换及第 27 节重复出现时的阶数比较。[`ReplaceSlots`](../STLC3/ReplaceSlots.lean)、[`ReplaceFlow`](../STLC3/ReplaceFlow.lean)、[`ReplaceWord`](../STLC3/ReplaceWord.lean)、[`ReplaceSaving`](../STLC3/ReplaceSaving.lean)、[`ReplaceUpper`](../STLC3/ReplaceUpper.lean)、[`ReplaceContradiction`](../STLC3/ReplaceContradiction.lean)、[`RiseOrder`](../STLC3/RiseOrder.lean)、[`RiseRepeat`](../STLC3/RiseRepeat.lean)。在相隔三个完整周期时选出原表内的三个位置，验证真实三段流、费用分解和可行性。对有限指标统一选取足够大的价格分离因子，以原下界的一半为上界得到严格矛盾。Rise 记录需由增序推出的条件。两次同高度的 Rise 给出严格的阶数变化，排除 b=1；b>1 时以早一次的费用和高度界调用替换矛盾。

### 第 27 节，排除系数上升并合并正反方向

第 27 节共同尺度与费用阈值。[`PivotInequality`](../STLC3/PivotInequality.lean)、[`AlignedInward`](../STLC3/AlignedInward.lean)、[`SortBounds`](../STLC3/SortBounds.lean)、[`SortGroup`](../STLC3/SortGroup.lean)、[`SortAmounts`](../STLC3/SortAmounts.lean)、[`SortCommon`](../STLC3/SortCommon.lean)、[`SortPressure`](../STLC3/SortPressure.lean)、[`SortCosts`](../STLC3/SortCosts.lean)、[`SortSmall`](../STLC3/SortSmall.lean)、[`SortBalance`](../STLC3/SortBalance.lean)、[`SortThreshold`](../STLC3/SortThreshold.lean)、[`SortLower`](../STLC3/SortLower.lean)。将内向条件和系数增序送到首个径向字母的坐标图，统一有限指数上界和各图排除率。由费用等式、二阶排序和压力约束得到 bridgecomp，包括 b=1 的单独证明。利用阶数网格的统一上界，对两端相应符号推出明确的正费用下界；常数只取决于有限指标。

第 27 节大半径端符号与严格增序的必要条件。[`SortPowers`](../STLC3/SortPowers.lean)、[`SortGrowth`](../STLC3/SortGrowth.lean)、[`SortSeparation`](../STLC3/SortSeparation.lean)、[`SortLoss`](../STLC3/SortLoss.lean)、[`SortDomination`](../STLC3/SortDomination.lean)、[`SideDegree`](../STLC3/SideDegree.lean)、[`SortSide`](../STLC3/SortSide.lean)、[`SortRemainder`](../STLC3/SortRemainder.lean)、[`SortOrientation`](../STLC3/SortOrientation.lean)、[`SortSign`](../STLC3/SortSign.lean)、[`SortIncrease`](../STLC3/SortIncrease.lean)。证明按共同高度加权的费用增长，并用统一有限阈值推出高度指数下降及小端费用可忽略。单独比较小半径端字母的首项阶数，区分两端的第二坐标幂次；相等时调用阶数网格。再用两端费用等式、Fsort 和一次幂排除，推出 ac≤0 及 increase 的四项必要条件。

第 27 节较小尺度的恢复。[`RiseInputs`](../STLC3/RiseInputs.lean)、[`RiseBounds`](../STLC3/RiseBounds.lean)、[`RiseLeft`](../STLC3/RiseLeft.lean)、[`RiseRight`](../STLC3/RiseRight.lean)、[`RiseExtraction`](../STLC3/RiseExtraction.lean)。已有更大半径的较早位置时，先用右端主项正性控制小半径端的费用和共同主项，再由个别首项的指数与转折不等式控制左端尺度。证明右端费用可忽略，左端费用和右端共同主项同阶。分别用个别一次幂排除与二阶不等式，完成从系数增加到 Rise 全部条件的推导。

第 27 节的系数排序与内向情形的排除见 [`RiseBlocks`](../STLC3/RiseBlocks.lean)、[`NoCoefficientRise`](../STLC3/NoCoefficientRise.lean)、[`ConstantLateral`](../STLC3/ConstantLateral.lean)、[`InwardPrimitive`](../STLC3/InwardPrimitive.lean)、[`InwardFees`](../STLC3/InwardFees.lean)、[`InwardSum`](../STLC3/InwardSum.lean)、[`InwardFloor`](../STLC3/InwardFloor.lean)、[`InwardConclusion`](../STLC3/InwardConclusion.lean)。若每个指定长度的子段都出现一次严格上升，间隔选取三次首个横向字母和左邻纵向字母都相同的上升。在同一个参考坐标中，第一次提供半径曾经严格较大的见证，另两次违背前述重复排除。故存在无上升的子段，子段内相邻两轮迫使纵向系数相同。换参考系仍有此性质。由校准和非零主项得到严格符号。若一个完整纵向区间末端的费用小于阈值的一半，各段均可用末端主项作误差尺度。对协态减去主项后的量逐段求和，两端旋转估计迫使首尾主项等价。首段初始费用的下界排除内部接点并与反设矛盾。由此所得末端下界代入其后横向区间的比较，排除足够长的排序区间。长度只依赖字母表。

第 27 节末的统一计数和原定理见 [`SortingLength`](../STLC3/SortingLength.lean)、[`StableLength`](../STLC3/StableLength.lean)、[`RunBound`](../STLC3/RunBound.lean)、[`ReachableBall`](../STLC3/ReachableBall.lean)、[`Theorem12`](../STLC3/Theorem12.lean)。对每个固定流盒族先取有限幂指数表，再依次对充分大的连续整组数、每组周期数和组内价格比排除全部 `Run`。固定表和界的选择先于实际控制列表。把 `Hierarchy.Family.no_runs` 同时用于正向与反向，再与 `Hierarchy.Family.forced_runs` 对接，得到 `System.STLC.powerBall`。原有 `System.PowerBall.jetPersistence` 给出第二项。`STLC3.theorem_1_2 : STLC3.Theorem_1_2` 的证明直接以原命题定义为类型。
