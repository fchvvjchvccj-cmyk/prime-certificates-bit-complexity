# 素性证书生成与验证的位复杂度

[Goldbach 官方题面 · L-prime-certificates-faster-uniform-bit-race](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race)

**A、B、C、D 已合并，E、F 的严格时间界仍待证明。** 已有一对固定程序满足全部正确性条件。现有多项式时间上界还不能推出严格竞速。

## 研究导航

[研究记录目录](docs/INDEX.md) · [可复用的数学结果](docs/RESEARCH-PRIME-BRIDGES.md) · [多个条件如何共用一个见证](docs/assets/LOCAL-WITNESSES.md) · [复验说明](docs/PUBLICATION.md)

题目要求同一对固定双栈程序同时满足正确性和两条严格的时间界。验证端按预算内所有输入的最坏路径计时，制证端要计入失败重试。单次代数运算次数、算法模拟和完整机器运行时间在各份报告中分别讨论。

| 研究方向 | 2026-12-15 收录的研究记录 | 代码入口 |
| --- | --- | --- |
| 机器语义、首次停机与最低成本 | [A 至 D 总装](docs/worklog/2026-12-12-bit-race-abcd.md) | [ABCD](BitRace/ABCD.lean) |
| E、F 联合计时与重放 | [时间目标与接口](docs/EF.md) · [联合研究记录](docs/worklog/2026-12-14-dot-ef-progress.md) | [Speed](BitRace/Speed.lean) · [重放模块](BitRace/Replay) |
| Lucas 共享幂与连续模平方 | [第 43 轮带权双模接续与真实平方](docs/worklog/2026-12-15-lucas-dual.md) | [LucasDualCRT](lean/LucasDualCRT.lean) |
| 统一制证与验证 | [第 40 轮真实阶选取与卷积筛](docs/worklog/2026-12-15-screen-order.md) · [解析附录](docs/worklog/2026-12-15-screen-shift.md) | [RaceScreen](research/uniform/lean/RaceScreen.lean) |
| E3 合数快速拒绝 | [第 44 轮子集同步与三个真实因子的差值](docs/E3-delta.md) | [DeltaBound](tools/e3/DeltaBound.lean) |
| E0a 快速素性判据 | [低重数支撑与复乘临界点的整数下降](docs/E0a-low.md) · [研究索引](docs/E0a.md) | [LoLift](tools/e0a/LoLift.lean) |

[Lucas 计时对照](docs/worklog/2026-12-15-lucas-dual-cost.md)在原 83 位同组宽样例上把制证和验证的合计步数从 395,719 降到 360,331。统一制证第 40 轮的三个全局费用上界属于纸笔推导，Lean 模块覆盖其中的局部不等式。

这些路线对输入结构、因子供应和访问模型的假设各不相同。请结合原报告中的条件、反例和未解部分阅读。本版没有对合并后的整库重新编译。

### 共享模块的两个版本

联合验证使用 `lean/` 中的 120 个 `Race*.lean` 文件，与 E0a 的 `EuclidStrip` 等名称一致。联合入口可用 `lake build BitRace.EndpointRace` 构建。E3 的验证脚本见 [tools/e3](tools/e3)。

复现统一素性研究时，在独立工作副本中将 [research/uniform/lean](research/uniform/lean) 的 365 个文件覆盖到 `lean/`。其中 33 个恢复原名和定义，332 个补入后续研究，与其余 87 个共用文件组成原版 452 个模块。按该研究记录单独编译，避免混用两种命名空间。

从 [ABCD 总装](BitRace/ABCD.lean) 开始阅读。`Integration.frozen_iff_minima` 给出[冻结命题](lean/Conjectures/PrimeCertificates/FasterUniformBitRace.lean)与最低费用比较的双向等价。`Integration.fixedPairABCD` 将首次停机、正确性和剩余的速度目标放在同一对固定程序上。详见[证明路线和版本记录](docs/worklog/2026-12-12-bit-race-abcd.md)。

```mermaid
flowchart LR
    A["A 首次停机"] --> D["D 固定机器正确性"]
    B["B 最低费用路径"] --> E["E 核验时间小于 V"]
    B --> F["F 期望制证时间小于 U"]
    B --> G["同位数 Miller 比较"]
    C["C 素数见证"] --> G
    F --> G
    D --> T["原题"]
    G --> T
    E --> T
    F --> T
    classDef done fill:#d9f1e5,stroke:#267154,color:#132e22
    classDef todo fill:#ffedc2,stroke:#966314,color:#4e3505
    class A,B,C,D done
    class E,F,G,T todo
```

绿色表示已证明，黄色表示仍有前提。Miller 比较只等 F。D、E、F 必须使用相同的机器、随机叶集和时间函数。

## 证明进度

| 任务 | 进度与接口 |
| --- | --- |
| A · 双栈机首次停机证明 | 已完成。[FirstHalt](lean/Conjectures/PrimeCertificates/FasterUniformBitRace/FirstHalt.lean) 提取首次停机时间，D 已接入 |
| B · CM 最低成本路径 | 已完成。[CMPath](lean/Conjectures/PrimeCertificates/FasterUniformBitRace/CMPath.lean) 给出最低费用，`Integration.affordablePath` 证明所有 `b ≥ 65` 的 `AffordablePath b` |
| C · Miller 比较下界 | 已完成。[MillerLower](BitRace/MillerLower.lean) 证明每个 `b ≥ 5` 都有严格超过 `b²` 的素数见证 |
| D · 固定制证机与核验机的正确性 | 已完成。`Integration.fixedPair` 对同一对机器证明 [`GeneratorCorrect M` 和 `VerifierCorrect M`](BitRace/Correctness.lean) |
| E · 最坏核验时间 | `Integration.verifierBound_iff` 归约到每个预算内输入的时间严格小于 `CM.V b` |
| F · 期望制证时间 | `Integration.generatorBound_iff` 归约到每个素数的含失败重试期望严格小于 `CM.U b` |

共享机器与成本定义见 [Model.lean](BitRace/Model.lean)。[BitRace.lean](BitRace.lean) 中的 `assemble` 说明如何将各项结果合并为 `MeetsTarget M b₀`。

### C · Miller 比较下界

令 $n=2^{b-1}$。若 $3$ 整除 $n+1$，在 $(n,2n]$ 中用 Bertrand 定理。否则 $n$ 除以 $3$ 余 $1$，在 $(n+1,2n+2]$ 中用 Bertrand 定理。两种情形都得到 $n+1<p<2n$，因而 $p-1$ 不可能是二的幂。

- `exists_miller_gt_sq` 处理奇数部分、自然对数、向下取整与截断减法，给出 $b^2<\mathrm{miller}(p)$。
- `millerWitness` 与 `Integration.millerWitnessD3` 分别提供仓库和 D3 的见证接口。
- `Integration.miller_of_generator` 用 B 和 C 消除了路径与素数见证两个前提。给定 F 后，同一个 $p$ 覆盖全部同位素数输入。

### D · 固定机器正确性

- [x] 构造一个 `Machines` 实例，固定程序、编码、输出和首次停机计时函数。
- [x] 对接 A 的首次停机证明。运行到指定步数必须得到声明的结果，少一步必须返回 `none`。
- [x] 证明随机串集合无前缀冲突、权重和为 1，且每个素数都有成功分支。
- [x] 证明每个成功分支都输出非空、预算内且能通过核验的证书。
- [x] 对所有输入和证书证明核验机停机及接受可靠性。超长证书也在正确性的量词范围内。
- [x] `prime_of_success` 已从制证与核验正确性推出成功分支对应素数。

E 负责预算内证书的最坏核验时间，F 负责素数输入的期望制证时间。两项速度证明都要覆盖每条合法路径。修改机器定义时，请同时检查 D、E、F 三处接口。

### 接入 E、F

```lean
import BitRace.ABCD

open BitRace

#check Integration.target_iff_speed
#check Integration.frozen_iff_minima
#check Integration.fixedPairABCD
#check Integration.frozen_of_fastDecider
```

- **通用方案**使用 `Integration.frozen_iff_minima.mpr`。为同一个 `M` 给出两项正确性和同一起点之后的最低费用比较。各项起点不同时取它们与 65 的最大值。
- **一位证书方案**用 $u(n)$ 表示消除空跳转后的判定时间。生成耗时 $u(n)+1$，核验合法格式耗时 $u(n)+2$，其他格式只需 2 或 3 步。对这种封装，E 和 F 合在一起恰好要求每个充分大的位数 $b$ 上，所有 $b$ 位自然数满足 $u(n)+2<V(b)$。若构造出满足 `D3.FastDecider` 的判定机，`Integration.frozen_of_fastDecider` 可直接推出母题，无需另证 C。

## 研究记录

[最初拆题与有限检查](docs/worklog/2026-12-12-faster-uniform-bit-race.md) · [A 首次停机](docs/worklog/2026-12-12-bit-race-first-halt.md) · [B 最低成本](docs/worklog/2026-12-12-bit-race-cm-b.md) · [D1 一位证书](docs/worklog/2026-12-12-bit-race-d1.md) · [D2 精确模拟](docs/worklog/2026-12-12-bit-race-d2.md) · [D3 条件归约](docs/worklog/2026-12-12-bit-race-d3.md)

[证明源码](lean/Conjectures/PrimeCertificates) 含 D3 的全部 32 个 Lean 文件。后续版本沿用仓库的 `Bits`、`Code` 和 `run`，通过 `run_eq_loop` 核对解释器，避免重复定义。旧判定机的 23 个依赖位于 [Uniform](lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform)。

## 构建和复验

安装 [elan](https://github.com/leanprover/elan) 和 Git 后运行以下命令。

```sh
git clone https://github.com/fchvvjchvccj-cmyk/prime-certificates-bit-complexity.git
cd prime-certificates-bit-complexity
lake exe cache get
lake build
```

[lean-toolchain](lean-toolchain) 固定 Lean 4.36.0，[lake-manifest.json](lake-manifest.json) 固定依赖版本。单独验证 C 时运行 `lake build BitRace.MillerLower`。运行 `lake build BitRace.ABCD` 会同时编译机器、归约和总装接口。

在装有 Bash、Python 3 和项目工具链的环境中，可进一步运行以下命令。脚本从入口读取冻结原文，检查其 SHA-256，生成独立核对模块并审计公理。每次运行的记录存放于忽略的 `.lake/` 子目录。加上 `--replay` 会逐模块执行 `leanchecker`，需要文件系统支持硬链接。

```sh
bash tools/bit-race-d2/check.sh
bash tools/bit-race-d3/check.sh --replay
```

2026-12-12 的整库构建覆盖 39 个 ABCD 模块和独立的 Lucas 模块。ABCD 审计核对了 1,506 个项目声明和 6 条独立定理，公理依赖仅含 `propext`、`Classical.choice`、`Quot.sound`。本地复验不代表 Goldbach 已采纳母题证明。

## Lucas 共享幂

给定正整数 `m` 和已知素因子集合 `Q`，用一条加法链同时计算同底数的 `m` 次幂和所有 `m/q` 次幂。下例以 11 次模乘得到指数 60、30、20、12 的结果。链长上界只计算模乘次数，E、F 仍需核算完整的逐位成本。

```sh
lake build Conjectures.PrimeCertificates.UpperLucasSharedPowers
python3 -B tools/lucas_shared_powers.py 60 2 3 5 --mod-powers 7 61
python3 -B -m unittest -v tools.test_lucas_shared_powers
```

### 连续平方与 Lucas 判定

[五轮证明、算法和复现实验](docs/worklog/2026-12-12-lucas-fusion.md) · [判定计划](tools/lucas_dictionary.py) · [公开方法对照](tools/benchmark_lucas_compare.py)

使用 `lake build LucasResearch` 构建五个扩展模块。下面的判定接口要求因子集合含 2。它只检查给定的 Lucas 条件，因子素性和分解完整性由外层证书保证。需要输出全部商幂时沿用上面的接口。

```python
from tools.lucas_dictionary import plan_dictionary

p = plan_dictionary(30, [2, 3, 5], mode="compact")
assert p.verify([2, 3, 5]) and p.counts == (3, 2)
assert p.check(3)
```

对 28 个结构化大数样本，`compact` 相较联合分桶对照的模运算总数减少 5.32%。计入构链时间，单底数验证时轻量补积树在 28 例中都更快。批量复用的收益取决于因子结构，详见实验记录。

## 统一多项式时间机器对的单模数优化

[算法与证明笔记](docs/worklog/2026-12-12-uniform-pair-algorithms.md) · [研究版](lean/Conjectures/PrimeCertificates/UniformPairResearch.lean) · [固定双栈机版](lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair.lean)

两版都至多对一个模数做多项式同余检查。研究版用大小步法共享中间幂，证明了同余检查项数上界为 $O(b^{7/2})$，其中 $b$ 是输入位数。固定双栈机版用有界循环实现相同的选模条件，证明一位证书的制证和验证具有统一多项式时间上界。E、F 所需的严格逐位时间比较仍待证明。

两个入口可随 `lake build` 一起构建。它们各自定义了 `UniformPair` 下的同名常量，请在不同的 Lean 文件中分别导入。研究版可与原有 ABCD 模块一起使用，固定双栈机版应单独导入。

```sh
bash tools/uniform_pair/verify_formal_single.sh
bash tools/uniform_pair/verify_single.sh
# 加上 --full 可强制测试完整的多项式同余分支。
```

## 相关题面

- [Lucas 共享幂](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-upper-lucas-shared-powers) 可用于研究模幂运算的复用。
- [统一多项式时间机器对](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-upper-uniform-polynomial-pair) 可用于比对机器和正确性接口。迁移时仍需单独证明本题要求的严格时间界。
