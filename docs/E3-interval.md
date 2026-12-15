# E3 · 无条件指数试除范围

命名空间 `BitRace.Replay.Composite.DuoStop.Growing.Interval`。本轮在 [增长试除构造](E3-growing.md) 上去掉外部 Jacobsthal 界前提，同时缩小指数。下文的 b 为实际输入位长，size 为二进制位数。

## 同一合数上的结论

[family](../tools/e3/IntervalLive.lean) 给出任意预设的 W>0、M≥131072 和位长下限下的奇合数 n≡1 mod W。所有从 2 到 2^⌊b/53⌋ 的整数都不整除 n。原 `Stress` 的条件全部保留。每个目标类都有实际标记数和缩放后底数同时互素的字，通过前筛，所有整除 n−1 的正指数避开 ±1。由 `Stress.chosen` 可特化到 Octant 在 n 的最低块选出的类。

这是存在性构造，未指定每个位长都有样例。算法不预先获得构造素因子 p。无条件结论和带 `Quadratic` 前提的 2^⌊b/20⌋ 分开。后者仍然更强。

## 证明思路

参考 [OpenAI 第 021 组](https://github.com/openai/math/blob/main/lean/docs/021.md) 所研究的区间幸存问题与[二次界证明入口](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Jacobsthal/Conclusions/QuadraticBound.lean)。本轮独立证明较宽的多项式界，全程在本项目 Lean 4.36.0 与固定 Mathlib 上完成，不需要导入外部项目。

* [IntervalCount](../tools/e3/IntervalCount.lean) 固定区间 (y,y+L]。令 C(S,d) 为 d 乘上通过 S 中全部素数试除、又能被 d 整除的整数个数。令 D(S)=∏(1−1/q)。空集时 |C−L|≤d，加入与 d 互素的新素数 q 时精确得到 C(S∪{q},d)=C(S,d)−C(S,qd)/q。
* [IntervalBand](../tools/e3/IntervalBand.lean) 对每个 q 递推两个误差。第二支多消耗一个 q 因子，允许误差翻倍。用 [IntervalStep](../tools/e3/IntervalStep.lean) 的单调性处理精度降至零的边界。因此单段的误差放大因子至多 2∏(1+2/q)。
* [IntervalMass](../tools/e3/IntervalMass.lean) 在 √Q≤q<Q 内，由 ∏q^⌊Q/q⌋ 整除 Q! 和 Q!≤Q^Q 得 ∑⌊Q/q⌋≤2Q。按奇偶性将这些素数单射到长度为 ⌊Q/2⌋ 的区间，得 ∑1/q≤5/2。[IntervalRatio](../tools/e3/IntervalRatio.lean) 用指数函数展开至三次项，证明 (1+2/q)/(1−1/q)≤exp(3/q)。乘积至多 2^11，计入首因子 2 共需 12 位精度。
* [SharpChunk](../tools/e3/SharpChunk.lean) 大段取 Q=2^l，l≥64。取 d=2^(⌊l/2⌋−1)，k=Q/d。段内素数都大于 d，故可从 Q! 中约去 (d!)^k。将 1 至 Q 分成 d 组、每组 k 项，上界为 (d!)^k·k^Q。于是 l·∑⌊Q/q⌋≤(l+3)Q。由 primorial(Q)≤4^Q 得段内素数个数至多 4Q/l。[SharpMass](../tools/e3/SharpMass.lean) 合并得到 ∑1/q≤1+7/l≤9/8。此时乘积至多 2^5，连同首因子只需 6 位精度。小段保留原界。
* [IntervalSieve](../tools/e3/IntervalSieve.lean) 从 Q=2^l 递归到位长 ⌈l/2⌉。若 d·2^(B(l)+lt)≤L，B(l)=12(l−1)+6·size(l−1)+12·min(l,64)+6·min(size(l−1),7)，则误差至多 LD(S)/2^t。取 d=1、t=1。[IntervalLower](../tools/e3/IntervalLower.lean) 再给出 D≥2^(−11·size(l−1))。
* [IntervalGap](../tools/e3/IntervalGap.lean) 单独扣除大素因子。每个 q≥2^l 在该区间最多命中 2L/2^l 个位置。对正模数 u，若不同素因子数至多 k，a=size(k)≥131072，取 l=a+11(size(a)+1)+2。[polynomial](../tools/e3/IntervalPower.lean) 在每个非负起点、长度 2^(13a+⌊a/4⌋) 的区间中给出与 u 互素的整数。u 本身没有上限。
* 取 k=p，三幂参数 t=11a。由 2^69≤3^44 得 p⁴L≤3^t。于是 n²≤3^(66a)<2^(105a)，故最小因子 p>2^⌊b/53⌋。

## 实付时间边界

[IntervalTable](../tools/e3/IntervalTable.lean) 取 R=2^(2·size(b)+size(size(b))+2)。证明 R≤32b²·size(b) 且 R≤2^⌊b/53⌋。Mathlib 的 `Chebyshev.pi_ge_of_four_le` 给出 R 以内已有超过 b² 个素数。

[prime_serial](../tools/e3/IntervalClock.lean) 的前提是选中并通过前筛、固定轮筛、满足三幂门槛且上述素数全部落空时，目标后继的真实指令轨迹能给每个测试分配互不重叠的非空片段。`Trials` 允许任意顺序、额外操作及重复标签，只要求覆盖。由 `Segment.join` 及确定性得到该字实付超过 b²，违反任何固定余量的 Deadline。这个结论只排除这类逐项扫描。批量求余、一个片段同时筛多个数、先用其他机制拒绝时须重新验证前提。

若进入三幂分支，`DeepHalf.actual`、`enters`、`rejects`、`clock` 与 `Stress.post` 可沿用原兼容编码。只收一次选中门禁。原双轮价格下界仍需实际 HalfPath 和实做次数。若先用底数 2 的费马测试，这些整数均已拒绝，不收随后未走的投影。[仅选中字后继与任意宽短字](E3-selected.md) 补充了同一模数下的实际原入口和缩短标记的算术分支。特殊底数 2 的最优模幂费用、缩短标记的机器计时及全域整机时限仍未证明。

## 复验记录

沿用 [phase14](E3-growing.md) 的云端目录、环境与两轮已验证依赖。令脚本的首参数指向已验证的 phase14 库。复验用三项严格选项、逐模块 leanchecker 与公理白名单。

```sh
E3_LOG_DIR=logs/phase15 bash tools/e3/interval.sh logs/phase14/growing.build/lib pair11/lib
```

首版（范围 2^⌊b/90⌋）日志 `logs/phase15/interval.Z8CsBTPW`。12 个模块重编和重放，35 项公理检查通过。 对应 `R0172`。云端 e3-final15.tar 的 SHA256 为 `原校验值已省略`，检查点 `checkpoints/phase15/verified` 的 SHA256 为 `原校验值已省略`。

强化版在单独的 work16 目录复验，保留前次源码和清单。沿用绝对 LEAN_PATH，执行

```sh
cd work16
E3_LOG_DIR=logs/phase16 bash tools/e3/interval.sh ../logs/phase14/growing.build/lib ../pair11/lib
```

日志 `work16/logs/phase16/interval.23ydmogY`。14 个模块严格编译和内核重放，42 项公理检查通过。
对应本地提交 `R0173`，运行文件与云端一致。云端 e3-final16.tar 的 SHA256 为 `原校验值已省略`，检查点 `work16/checkpoints/phase16/verified` 的 SHA256 为 `原校验值已省略`。
