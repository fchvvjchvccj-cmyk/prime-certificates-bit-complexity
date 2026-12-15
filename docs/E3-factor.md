# E3 · 随位长增长的全一因子筛

2026-12-13，接续 [全一串位长试除](E3-length.md)。基线 `R0163`，分支 研究版，命名空间 `BitRace.Replay.Composite.FactorGate`。使用上轮验证库和其中的协作版三项门及 Coin.backend。未合并其他工作树。

## 1. 从单个反例到精确筛除范围

对 n = 2^b − 1，令 s = size(b)，即 b 的二进制位数。合数位长沿用上轮的直接拒绝。通过位长试除后，顺序检查

```text
q(k) = 2kb + 1，1 ≤ k ≤ s+1
F(b) = 2(s+2)b + 1
```

b≥8 时，命中任意一个能整除 n 的 q(k) 就拒绝。程序直接检查整除性，即使 q(k) 本身合成也能作为真因子使用。b<8 时不启用该拒绝条件，防止把 n 自身当成真因子。例如 b=5 时 q(3)=31=n。

[FactorDeadline.exact_screen](../tools/e3/FactorDeadline.lean) 证明，对素数 b≥8，前端拒绝 n 当且仅当存在小于 F(b) 的素因子。证明分两步。

1. [FactorMath.proper](../tools/e3/FactorMath.lean) 给出 1<q(k)<n，故命中必定表明 n 为合数，且有小于 F(b) 的素因子。
2. [FactorFloor.prime_shape](../tools/e3/FactorFloor.lean) 对每个素因子 p 证明 2 模 p 的阶恰为 b。于是 b 整除 p−1，加上 p、b 均为奇数，得到 2b 整除 p−1。放行时 p≥F(b)，而且每个 0<x<F(b) 都与 n 互素，见 `prime_floor` 和 `coprime_below`。

## 2. 共用一份位长的双栈程序

[FactorCells](../tools/e3/FactorCells.lean)、[FactorSpin](../tools/e3/FactorSpin.lean)、[FactorReset](../tools/e3/FactorReset.lean) 使用 W=2s+1 列，每列五位加一个栈标记。列内保存位长 b、轮内计数 d、半模数 h、余数 r 和进度标志。换模由一次往返完成，设置 h←h+b、d←0、r←0，消耗一个进度标志。对同一个 h=kb，恰做 b 次往返，保持 r=(2^d−1) mod (2h+1)。

```text
r < h 时，r ← 2r + 1
r ≥ h 时，r ← 2r − 2h
```

[FactorCount](../tools/e3/FactorCount.lean) 和 [FactorLoad](../tools/e3/FactorLoad.lean) 对位长试除恢复的全一串计数。计数器每增长一位，同时补一个高位空列。检查不同的 k 时都复用这份数据。全程不再读入原始带，不读随机位。[FactorEngine](../tools/e3/FactorEngine.lean)、[FactorRound](../tools/e3/FactorRound.lean)、[FactorRun](../tools/e3/FactorRun.lean) 证明逐条指令的执行以及第一次命中就退出。仅末轮向另一栈逐步写入 b 个真位，为放行准备原输入。

[算术张量几何原文](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L148-L181) 的共享索引计权有助于检查哪些信息可以共用。这里共享的是 b 和工作区，程序仍为每次换模和每次读写付费。论文的[双误差估计及推论](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L283) 涉及张量限制、二进制分母、模二幂同余与范数条件。本轮没有建立它们与奇模数双栈程序的归约，所有时钟结论均来自实际 Runs 或 Step。

## 3. 精确费用与冻结接口

设本次共检查 j 个模数，1≤j≤s+1。每趟往返花 24W+4 步。位长试除通过后增加的步数为

```text
A(b,j) = 29b + 12s − 14 popcount(b) + 8
       + j (b+1)(24W+4) + [j=s+1] b + 6W + 2
```

[FactorTest](../tools/e3/FactorTest.lean) 的 `invoice` 与 [FactorRoute](../tools/e3/FactorRoute.lean) 的 `schedule` 保留分支信息。若位长试除已命中，增加费用为零。非全一串沿用协作版三项门的原步数。对全一串，前置 t 包含读入 2b、位长试除和实际发生的 A。前端命中总费 t+3；走一位抽样时空字总费也是 t+3，给出首位 c 则总费为 t+9+D.work T n [c]，任意后缀不改时钟。

[FactorBound](../tools/e3/FactorBound.lean) 与 [FactorFrozen](../tools/e3/FactorFrozen.lean) 给出以下两个界。`compiled` 在地址等价和入口为零条件下给出最小燃料，未枚举巨大地址表。

- b≥131072 时 4(t+3)≤b²，前端命中严格早于 V(b)。
- b≥16777216 时全一分支 300(t+3)≤b²。为沿用素数活跃路径 ⌊16b²/25⌋ 的预算，[FactorBudget](../tools/e3/FactorBudget.lean) 与 [FactorClose](../tools/e3/FactorClose.lean) 取 E=F=max(M,16777216)。上轮对应的充分阈值是 4194304。机内分流 M 未改，非全一分支仍适用原重试估计。

[FactorLedger.exact_deadline](../tools/e3/FactorLedger.lean) 只在观察器放行且标记活跃时要求后端费用。[FactorReduced.last_pair](../tools/e3/FactorReduced.lean) 精确保留两条标记的时钟。`solve` 仍要求同一后端有 Safe、素数活跃字全部接受、素数费用上界及两类合数时限证明。OtherCases 负责非全一漏筛。MersenneCases 只负责 b 为素数、动态因子筛及观察器均放行的全一合数，两条路径都要在最坏前置费预算内。尚无全域 E3。

## 4. 回归与达到边界的合数

[独立复算](../tools/e3/factor_checks.py) 检查 b=2 至 512、小输入误拒、余数与模幂一致性、小素因子穷举、分段费用和大样本。下表给出程序公式的复算值，未对整张地址表作逐步模拟。t 未含停机。

| b | 原前置费 | 新增 A | 合计 t | 结果 |
|---:|---:|---:|---:|---|
|131072|20578798|0|20578798|位长因子 2|
|131073|33336870|0|33336870|位长因子 3|
|147503|521038192|135851505|656889697|首个候选 295007 命中|
|147709|521829056|2507820672|3029649728|检查 19 个候选后回退|
|220729|274229182|0|274229182|位长因子 103|

[FactorExample](../tools/e3/FactorExample.lean) 证明 `old_hit` 和 `first_hit`，并给出新样本 b=147709。b 是素数，p=5908361=40b+1 整除 n。前 19 个候选均未命中，`sharp` 证明 p 是最小素因子，恰为 F(b)。n 与 111546435 互素，因此配置为该模数的 Scout.sieve 放行。

[FactorOrbit](../tools/e3/FactorOrbit.lean) 固定 K=16384，N=10。实际解码值 v 满足 2^163840 v≡19 或 27 (mod n)。模 p 分别是 4082461 与 3313661。两者的八次幂分别是 4553669 与 5543903，均异于 1，且其 738545 次幂等于 1。故两条路径都不能通过直接连续平方遇到正负一而提前退出。

[FactorDeadline](../tools/e3/FactorDeadline.lean) 的 `full_cost` 用内核证明 A=2507820672。`example_reached` 在 M≤147709、观察器放行和同一前端已安装的条件下，给出空字及任意首位和后缀的精确费用。Lean 表达式保留原位长试除的往返次数，表格中该项由 Python 复算。V(147709)=14545834384，五列完整 3188 段费用为 15670853688。`example_excess` 证明若某一实际字的后端至少要花这个数，则连同已证明的前置开销，超出 V 至少 3633135403 步。这一保守差额尚未利用位长试除与装帧的正费用。未证明其他算法也会超时，未得到无界的素指数合数族。

## 5. 云端独立复验

独立盘目录 `${WORKDIR}`，使用 [上轮验证库](E3-length.md) 及同版工具链 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。仅重编本轮模块，未重编协作仓库全库。将同一源码提交中的 tools/e3/Factor*.lean 与两个脚本放在 work23 的对应位置。进入 work23 执行以下命令。[factor.sh](../tools/e3/factor.sh) 会新建隔离目录，逐模块保存校验记录。

```sh
set -eo pipefail
export TMPDIR=$PWD/../tmp TEMP=$PWD/../tmp TMP=$PWD/../tmp XDG_CACHE_HOME=$PWD/../cache XDG_STATE_HOME=$PWD/../state
bash tools/e3/factor.sh ../work22/logs/length.build/lib
python3 -IB tools/e3/factor_checks.py
```

代码提交 `R0056`。云端会话 e3-check23a 已退出，logs/donea 为 OK。隔离目录 `logs/factor.h9vIA7Ed`，21 个 Lean 模块通过严格编译和 leanchecker 内核重放，92 条公理检查通过，允许 propext、Classical.choice、Quot.sound。逐模块摘要见 steps，独立回归见 logs/regression-final。

归档 `e3-final23-R0056.tar` 的云端 SHA-256 为 `原校验值已省略`，归档的 Git 提交号已核对，23 个文件与运行源码逐字节一致。检查点 `checkpoints/verified` 共 51 条，SHA-256 为 `原校验值已省略`。复核命令如下。

```sh
sha256sum --quiet -c checkpoints/verified
(cd logs/factor.h9vIA7Ed && sha256sum --quiet -c SHA256SUMS)
```
