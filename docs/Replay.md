# 随机重放与 F 的三项估计

[原题](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) · [给 E 端的交接](E0-handoff.md) · [Lean 入口](../BitRace/ReplayRace.lean)

**当前进度**　有限选择树已能编译为原题的两台固定机器。通用 F 已等价地拆成三项数值估计，重放方案已证明计时和拒绝归约。仍需找到兼具可靠性、低核验成本和足够成功率的具体判据。本分支没有宣称完整母题已解决。

## 从哪一个定理开始

| 当前具备的资料 | 可用入口 | 仍需给出的量 |
| --- | --- | --- |
| 任意正确机器对 | [`frozen_iff_parts`](../BitRace/Replay/Split.lean) | 同一个候选上的 E 以及下面 F1、F2、F3 和费用比较 |
| 有限随机核心 | [`frozen_of_replay`](../BitRace/Replay/Bridge.lean) | 正确性、完整叶峰值与加权生成费用 |
| 不希望逐叶展开 | [`frozen_of_rules`](../BitRace/Replay/Local.lean) | 每步不变量、剩余步数和期望收益估计 |
| 只考虑奇数输入 | [`OddPlan.frozen`](../BitRace/Replay/Preparation.lean) | 成功可靠、阈值以下完整性、奇数拒绝成本和大素数收益 |
| 两套互补的充分判据 | [`TwoTests.Tests.frozen_of_cheap_miss`](../BitRace/Replay/Reduction.lean) | 固定程序、整体覆盖、两边的最坏时间与素数上误拒的费用 |

这里仅第一行是对一般证书原题的双向等价。其余是不同的充分路线，不需要全做。

## F 的一般拆分

对一个固定候选和素数 $p$，记 $s$ 为成功概率，$W_+$、$W_-$ 为成功叶、失败叶的加权成本，两项均按一次尝试计算。令 $b=p.\mathrm{size}$，则原条件为 $W_++W_-<U(b)s$。用同一组函数 `Bounds` 分别估计

| 子任务 | 函数 | 验收条件 |
| --- | --- | --- |
| F1 · 成功质量 | `rate` $=\rho$ | $s\ge\rho$ |
| F2 · 成功条件均值 | `success` $=S$ | $W_+\le s S$ |
| F3 · 失败叶总贡献 | `failure` $=D$ | $W_-\le D$。若已知每个失败叶不超过 $f$，可用 $(1-s)f$。 |

最后证明 `Balanced`，即 $\rho>0$、$S<U(b)$ 且 $D<\rho(U(b)-S)$。各项起点可独立选择。反过来可取 $\rho=s$、$S=W_+/s$、$D=W_-$，故拆分等价。此写法没有将 F3 再乘一次失败概率。程序和时间函数须保持一致。

## 随机重放的实际费用

[核心](../BitRace/Replay/Core.lean)只有读整数、选择、两个栈的读写和停机。每次选择读一个公平随机位。制证机同时复制它，包括最终失败的分支。核验机在同一路径上读证书，在末尾检查一次。输入相关的树是证明对象。运行时控制表只依赖有限程序和固定地址映射。

[完整叶](../BitRace/Replay/Tree.lean)前缀无关且总概率为 1。若 $t$ 已含核心停机，长度为 $\ell$ 的完整选择串在两台程序上分别收费 $g=t+\ell$、$v=t+1$。见[精确模拟](../BitRace/Replay/Simulation.lean)与[两台程序的正确性](../BitRace/Replay/Pair.lean)。成功串必须非空。没有使用随机位的程序可以加一次二选一，即使两边执行相同逻辑也要给它计费。

[差额定理](../BitRace/Replay/Gap.lean)把 $\Delta=U-V$ 写成最低费用路径上所有父节点之和。若路径有 $h$ 条边，末节点为 $x_h$，父节点中有 $o$ 个奇数，则

$$
\Delta+2x_h+o=2b+4h,\qquad 2b-125\le\Delta\le2b+4\,\mathrm{size}(b-4)\quad(b\ge65).
$$

因此成功叶贴近 $V$ 时，失败和写出选择位可以共享的额外费用只有线性量级。精确地说，[F 的重放判据](../BitRace/Replay/Retry.lean)为

$$
W_- + \sum_{z\in ok}w_z |z|
< (\Delta+1)s+\sum_{z\in ok}w_z\big(V-(t_z+1)\big).
$$

若 $s\ge1/2$，成功叶满足 E，成功串长度不超过 $L$，失败生成最多花 $F$ 步，且 $L+F\le\Delta+1$，便由 `Tree.pays_of_gap` 得到 F。此处 $F$ 是每次失败的制证步数上界，已经包含写出。

## 两套判据如何变成一个可检查的任务

可用一枚公平随机位选取两套确定性程序。令 $u_0,u_1$ 为去除空跳转后的时间，均含停机。两者不必分别判定所有素数，只需接受集合的并恰为素数集合。

- E 恰好要求两个 $u_d+2<V$，覆盖全部输入。
- 若某个素数有 $k$ 套程序接受它，F 恰好要求 $u_0+u_1+4<kU$。
- 两套都接受时，E 自动给出 F。仅一套接受时，只要失败的那套满足 $u_{\rm miss}+2\le\Delta$，E 就足够。严格不等号的余量来自成功路径。

[TwoTests](../BitRace/Replay/TwoTests.lean) 已把两套程序编译进同一张表。`example_plan` 用原判素机和立即拒绝的程序给出成功率为一半的实例。它验证了接口的可实现性，原判素机的速度问题仍然存在。

## 在投入机器实现前筛掉超支方案

1. [任意制证机](../BitRace/Replay/InputCost.lean) 每条成功路径至少要用 $b+|z|+|c|+2$ 步。核心论证是随机带上所有停机字天然构成前缀码。由 Kraft 不等式和 D 的总权重条件，任何停机字都属于声明的叶集。在输入尾部复制整数自身将得到一个合数，若没读到整数末尾就无法区分它。
2. [期望随机位数](../BitRace/Replay/Coins.lean)至少为 $2(1-s)$。结合全部叶子的最低读写费用，[成功率的必要条件](../BitRace/Replay/Floor.lean)为一般方案 $(U-b)s>3$，本重放方案 $(U-b+3)s>5$。满足这些不等式还不足以获胜。
3. [Lucas 共享幂](../BitRace/Replay/Barriers.lean)只要覆盖 $p-1$，加法链就至少需要 $b-1$ 次加法。若每个成功叶都为每次加法完整写出 $b$ 位，便无法满足 F。此结论不排除非全宽或融合式实现。
4. [单模数区间](../BitRace/Replay/Scan.lean)满足 $r\ge b^2+1$，故试除项至少有 $b^2$ 个，非零平移至少有 $b^2-1$ 个。任意一个循环若每项都实际花至少一步，就已经超支。2048 位时，平移至少有 4,194,303 项。F 至少需要一条成功路径避开 1,386,230 项，E 的每条受限路径至少要避开 1,390,276 项。以上只给出逐项处理方式的条件性障碍，并未从一张具体提取的控制表推导逐条执行次数。

### 复验

```sh
lake build
lake env lean tools/bit-race-replay/CheckReplay.lean
lake env lean tools/bit-race-replay/CheckOptimized.lean
lake env lean tools/bit-race-replay/CheckCounts.lean
bash tools/bit-race-d3/check.sh
python3 tools/replay_costs.py tools/bit-race-replay/boundary.json
python3 -B -m unittest -v tools.test_replay_costs tools.test_bit_race_costs tools.test_lucas_shared_powers
```

原版与[单模数版](../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair.lean)均针对统一多项式时间题。它们同名的 `UniformPair` 声明不能混进同一个 Lean 环境。上面的两个单模数检查分进程运行，分别使用第二次过审源码中的 `select_bounds` 和研究目录中的实际项数 `checks`。

[边界样例](../tools/bit-race-replay/boundary.json)是模拟费用。2048 位，成功叶制证 2,804,027 步，失败叶制证 4,046 步，概率各一半。期望总步数 2,808,073，低于 $U=2,808,074$。失败多花一步就打平。JSON 的 `time` 填核心时间，写出和检查费用由计算器自动加上。计算器只检查给定费用，不验证判素性或控制表可实现性。

## 核验记录

2026-12-12，Lean 4.36.0，Mathlib 锁定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本分支保留 EF 基线、单模数成果 和最新 E 说明的提交历史。

- 默认构建通过。竞速入口审计覆盖 66 个模块、2,272 个声明和 12 条独立核对定理，依赖限于 `propext`、`Classical.choice`、`Quot.sound`。
- [解释器回归](../tools/bit-race-replay/CheckReplay.lean)验证选择位顺序、成功与失败、首次停机、空串、截断、追加位，以及偶数非素数五步内拒绝的具体运行等式。
- [优化版区间检查](../tools/bit-race-replay/CheckOptimized.lean)与[实际项数检查](../tools/bit-race-replay/CheckCounts.lean)分别通过。费用计算器和已有工具共 13 项 Python 测试通过。
- 复验只涉及本地代码和归约。尚未在研究台提交竞速题，也没有用上界假设替代需要实现的快速判据。
