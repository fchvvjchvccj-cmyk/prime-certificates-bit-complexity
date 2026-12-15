# E3 · 全一串的位长试除与双标记时钟

2026-12-13，接续 [多项等距与双标记](E3-power.md)。工作树 研究版，基线 `R0179`，命名空间 `BitRace.Replay.Composite.LengthGate`。本轮用协作快照 R0180 的三项筛和 Coin.backend。上轮 2 至 256 项筛是另一张程序表，没有把它的筛除范围算到这里。

## 1. 可以直接使用的结果

- [LengthFrozen](../tools/e3/LengthFrozen.lean) 的 `insert_guard` 安装一张固定有限表。`compiled` 在给定地址等价与入口零地址时证明命中分支的最小燃料。对每个证书，给 t+3 步恰返回拒绝和空输出，少给一步为 none。未生成整张地址表。
- [LengthReduced](../tools/e3/LengthReduced.lean) 的 `hit_ones`、`stopped_ones` 覆盖任意合数位长 b。对 n=2^b−1，b≥131072 且 b 为合数时，所有字均拒绝，费用至多 b²/16 且严格小于 V(b)。涵盖上轮 Hard 的整个无界族和 103 整除 b 的大位长族。b=1 由专门入口处理。素数位长回到原后端。
- [LengthLedger](../tools/e3/LengthLedger.lean) 的 `exact_deadline` 给出实际前置费 t 下的充要条件。`last_pair` 将素指数全一合数的后端义务精确缩到两个字。若 b 为素数且 0<x<b，`survivor` 证明 gcd(x,2^b−1)=1。因而 b 足够大时两个标记均活跃，观察器是否放行仍单独检查。
- [LengthExample](../tools/e3/LengthExample.lean) 的 `solve` 是通向 D3.Frozen 的条件定理。仍需同一后端给出安全性、素数活跃字全部接受、素数费用上界、OtherCases 与 MersenneCases。未构造满足它们的通用后端。

## 2. 同一台双栈机的时钟

[LengthRead](../tools/e3/LengthRead.lean) 与 [LengthRoute](../tools/e3/LengthRoute.lean) 在读数时同时记录是否全一和饱和到 3 的计数。奇数大于 1 时先用 2b 步。非全一走原三项判断，t=Ternary.label b j，重扫轮数满足原 near 与 rounds 约束，没有额外的查表指令。全一分支只对位长 b 试除，试除前无需证书或随机位。

令 s=size(b)。[LengthCount](../tools/e3/LengthCount.lean) 先在另一栈上累加二进制长度，用哨兵区分进位和未消费的输入。计数费为 9b−4 popcount(b)。[LengthLoad](../tools/e3/LengthLoad.lean) 的复制、封底、分列及交接再花 7s+4。每列记录 b、候选 d、当前倍数 r 的同一位，低位先出。见 [LengthCells](../tools/e3/LengthCells.lean) 和 [LengthWalk](../tools/e3/LengthWalk.lean)。列内进位和比较同时进行，越过最高列的进位直接判大，下一轮自增无条件覆盖旧倍数。

[LengthPath](../tools/e3/LengthPath.lean) 从 d=0 启动，先增至 1。候选依次取 2 至 b−1，对 d,2d,… 试加，第一次等于 b 就拒绝，大于 b 就自增候选。d=b 时所有较小候选已经排除。每次自增在另一栈写一个真位，所以走到 b 时正好恢复原输入。[LengthEngine](../tools/e3/LengthEngine.lean) 的 `execute` 将路径编译到 Sweep 的真实往返，退出前清空全列和封底。若退出时 d=i、总往返 j，则

```text
t = 2b + 9b − 4 popcount(b) + 7s + 4 + j(16s+4) + i + 4s+2
j ≤ b + Σ_{d=1}^b ⌊b/d⌋ ≤ b(s+2)
t+3 ≤ bound(b) = 13b + 11s + 9 + b(s+2)(16s+4)
```

[LengthBound](../tools/e3/LengthBound.lean) 按二次幂分块估计调和和。[LengthTest](../tools/e3/LengthTest.lean) 验证全一串的栈方向与交接。这里 t 不含奇偶入口和最后的验证费用。命中为 t+3，放行为 t+2 加后端树时间。素数上的每次尝试从原树信用扣 t+1。

## 3. 与协作版的一位程序逐字衔接

设 H=t+9+Engine.pack K b 1。读空字花 t+3。读到首位 c 后，无论后缀为何，费用都是 t+9+D.work T n [c]，其中已含首位、装载、最后验证或复制费用。观察器拒绝时总价至多 H。观察器放行后，低阶拒绝花 H，活跃字花 H+T.steps n [c]。这不假设两个标记独立，也不允许用某一字的节余弥补另一字的超时。

[LengthBudget](../tools/e3/LengthBudget.lean) 证明 103(pack+9)≤b²。在 K≥16384、8K≤M、M≤b 时，所有路径都有 H<V(b)。非全一沿用三项费用预算。全一在 b≥4194304 时还满足 300 bound(b)≤b²，故 2H+⌊16b²/25⌋<V(b)≤U(b)。[LengthClose](../tools/e3/LengthClose.lean) 用同一程序和重试信用取 E=F=max(M,4194304)，不修改机内阈值 M。中间区间的素数位长全一串未声称达到相同的重试余量。

`OtherCases` 是原 Coin.Fallback 限在非全一串上的部分。`MersenneCases` 仅要求素数 b 且 n=2^b−1 为合数、b≥M、D.kill n=false 时两条路径均满足 H+T.steps<V，其中保守地取 t=bound(b)−3。两者经 `reduce` 给出充分条件。判断某一台已安装机器的实际超时应使用 `last_pair` 或 `exact_deadline` 的真实 t，不能反推保守界失败就超时。

## 4. 回归与新反例

[独立复算脚本](../tools/e3/length_checks.py) 比对了 b=2 至 1024、三个 131072 邻域点和下列样本的因子与循环次数。下表按程序公式复算，未枚举整张有限表。

| b | 退出候选 | 往返 j | 前置 t | 结果 |
|---:|---:|---:|---:|---|
|131072|2|65537|20578798|拒绝|
|131073|3|109229|33336870|拒绝|
|147503|147503|1778315|521038192|回到后端|
|220729|103|930825|274229182|拒绝|
|4194304|2|2097153|826278517|拒绝|

新样本 b=147503 为素数，295007 整除 n=2^b−1。Lean 的 `counter` 还证明 gcd(n,111546435)=1，故对应的固定观察器放行。取 K=16384、M=131072 时 N=10。两个实际解码值 v 服从 2^163840 v≡19 或 27 (mod n)。模 295007 分别为 218141、154723，平方分别为 276767、273700，均不为 1，且平方的 147503 次幂为 1。由奇周期排除任意次直接平方得到正负一，见 `actual_value`、`never_pm`、`no_exit`，不需要假设见证因子为素数。

`clock_example` 给出 V(147503)=14505240305，五列长度 3188 的完整段费用 15670853688，单段超出 1165613383 步。这只排除在该输入上必须完整执行该段的候选。其他早退、换底、专用投影和并行算法需另算。该样本没有给出无界的素指数反例族。

## 5. 云端复验

使用与 [上一轮](E3-power.md) 相同的云端独立盘和工具链，Lean 4.36.0，Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。目录 `${WORKDIR}`。peer 指向 ../work21/peer，即协作快照 R0180。[length_peer.py](../tools/e3/length_peer.py) 提取 ScoutBill、BriefGuard、BriefPrice、CoinRace、CoinTail 所需片段，展开 Ledger.Base、Ledger.Honest 两个谓词。仅在前轮验证库上重编所需模块，未整体重编协作仓库。

[复验脚本](../tools/e3/length.sh) 每次在 logs 新建隔离目录。进入 work22，使用本轮 Git 中的 tools/e3/Length*.lean 和三个脚本，执行以下命令。

```sh
set -eo pipefail
export TMPDIR=$PWD/../tmp TEMP=$PWD/../tmp TMP=$PWD/../tmp XDG_CACHE_HOME=$PWD/../cache XDG_STATE_HOME=$PWD/../state
bash tools/e3/length.sh ../work21/logs/power.build/lib
python3 -IB tools/e3/length_checks.py
```

源码提交 `R0130`。云端会话 e3-check22a 已退出，logs/donea 为 OK。隔离目录 `logs/length.qebHb1LA`，16 个本地 Lean 模块、1 个协作抽取模块通过严格编译和 leanchecker 重放，逐模块摘要见 steps。公理检查共 87 条，其中本轮 74 条、协作抽取 13 条，仅允许 propext、Classical.choice、Quot.sound。调试时曾中断本轮已被替代的旧样例展开，最终版本用一般同余引理处理大幂。

归档 `e3-final22-R0130.tar` 的云端 SHA-256 为 `原校验值已省略`，Git 归档提交号已核对，19 个文件与运行源逐字节一致。复算日志 logs/regression-final 与初次复算一致。检查点 `checkpoints/verified` 共 43 条，SHA-256 为 `原校验值已省略`。

```sh
sha256sum --quiet -c checkpoints/verified
(cd logs/length.qebHb1LA && sha256sum --quiet -c SHA256SUMS)
```
