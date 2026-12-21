# 三维小时间局部可控性

公开 Lean 4 项目。定理 1.2 的证明项是 [`STLC3.theorem_1_2`](STLC3/Theorem12.lean)，其类型为原始命题 [`STLC3.Theorem_1_2`](STLC3/Statement.lean)。公开论文和定理陈述另作完整性核查，Lean 代码和脚本采用 Apache-2.0。

```lean
import STLC3.Theorem12

#check STLC3.theorem_1_2
#print STLC3.Theorem_1_2
#print axioms STLC3.theorem_1_2
```

对任意有限个输入，原点处漂移为零且小时间局部可控的三维实解析系统满足两项结论。

1. [`System.STLC.powerBall`](STLC3/ReachableBall.lean) 给出统一的正实数 `c, p, T₀`。每个 `0 < T < T₀` 下，半径 `c * T ^ p` 的整个原点开球都由时长不超过 `T` 的可测立方体控制实际到达。
2. [`System.PowerBall.jetPersistence`](STLC3/Transfer.lean) 给出一个正整数 `N`。任意同输入维数、各场在原点的零至 `N` 阶 Taylor 数据相同的实解析系统均小时间局部可控。阶数只依赖原系统，时间阈值可随扰动系统变化。

* [冻结版本、量词和依赖图](docs/DEPENDENCIES.md)
* [公开源码与接口核查](docs/SOURCES.md)
* [正文与证明模块对照](docs/PROOFS.md)
* [论文公式与原始声明的双向等价核对](scripts/PaperStatement.lean)
* [总入口](STLC3.lean) 与 [验收记录](docs/VERIFICATION.md)

Lean 和 Mathlib 版本固定在 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json`。根目录运行 `lake build` 构建总入口。首次使用须已取得对应工具链和依赖，可用 `lake exe cache get` 获取匹配版本的 Mathlib 缓存。

运行 `bash scripts/check.sh --clean` 在 `.lake` 下的新目录中从源码重编译本项目，复用锁定的依赖并保留已有构建。省略 `--clean` 可用原目录增量构建。从公开仓库根目录先进入 `formalization/`。两种方式都会检查论文基线、依赖版本、声明对应关系、主定理类型、模块覆盖、公理和传递依赖，最后执行 `leanchecker --fresh STLC3`。
