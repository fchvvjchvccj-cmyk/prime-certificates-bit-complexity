# E3 · 五行漏筛、同字回验与真实轮筛

本轮对齐 E0a 的 R0034、F 端 R0021 和 Lucas 共享幂 R0035。下文定理均在 `BitRace.Replay.Composite.SingleLate` 下。取 K = 16384，M ≥ 131072。旧进位族的 n 模 4 余 1，不能移到要求余 3 的 Single 分支。

## 同一模数和实际字

[SingleFamily](../tools/e3/SingleFamily.lean) 取任意大的 t ≥ 131072，使 1 到 65537 全部整除 t。令

    v = 4358144962 = 2·2179072481
    n = v·3^(8t)+1
    v+1 = 65537·66499

n 模 8 余 3，最小素因子恰为 65537。对小素数 p ≠ 3 用欧拉定理把 n 化到 v+1，另有 n 模 3 余 1。这里的无界性指位数，不能规避任意大的固定轮筛。

[SingleWord](../tools/e3/SingleWord.lean) 和 [SingleLive](../tools/e3/SingleLive.lean) 对每个 i < 8 构造一个真实字。写 b = n.size，w = 1+⌊3b/8⌋，U = 2^(w+3)，Y = 81·3^(3t)。比较八次幂得 400Y < U < 1200Y。取

    r = 49(8i+3) mod 64
    c = 64(⌊⌊U/Y⌋/64⌋+1)+r
    X = cY

于是 400 < c ≤ 1327，U < X < 2U，X 模 64 恰为 8i+3。用 LiveReuse.encode 还原长度 w 的字 z，Marked.base z = X。输入 X 和实际缩放值 a = decode n R X 都是单位。R = (2^16384)^N 在模 65537 下等于 1，a 同余于 81c，避开四次单位根 ±1、±256。由群阶为 2^16 得到 8 不整除 k 时 a^k 不等于 1。取 k = 12 和 2(n−1)，分别推出实际前筛通过和所有 e | n−1 都有 a^e ≠ ±1。

[SingleLate.family](../tools/e3/SingleLate.lean) 的量词是任给 M 和位数下界，存在同一 n，对每种门禁值 i 均有这样一个 z。结论包含 Dispatch.reached，未用额外证书或恢复帧以后的新随机位。没有给出合数上的字比例。增加双雅可比等筛选后须再证同字能过，不能沿用 a=2 的例子。

## 两种拒绝

* **单见证欧几里得筛**。任取 12 | d 且 d ≤ 2t，令 F = 3^(8t−d)，H = 2179072481·3^d，n = 2FH+1。取 s=0、u=(n+1)/4 为奇数，q=3，r=8t−d−1。v 不含 3。模数 4F 满足 n < (4F)^3。[SingleProbe](../tools/e3/SingleProbe.lean) 和 [SingleRows](../tools/e3/SingleRows.lean) 在原始 sieve 上展开五行，参数依次为 (2F+1,1,+)、(2F−1,1,−)、(2,2,+)、(1,2F−1,−)、(0,4F,+)。前四行共五项被模 5 或模 7 的非平方余数排除，余项不能还原真因子。末行的 2F+1 与 6F+1 也不整除 n。故 via 放行且不做 Lucas 迹。data、projected 给出输入条件与原 Single.test 的实际布尔值。x=a^(v·3^r) 不等于 1，x^(3^j) 从 j=0 到 d+1 都避开 ±1，末次回验失败。depthOK 证明 d=2t 同时满足 44+13·size(b)+2 ≤ d+1。任意自适应选层仍要核实其 d 是否在证明范围。
* **平方幂分支**。square 取 T = 3^(4t)，有 n−1 = T²v 且 v < T。同一个 a 上 x = a^(Tv) 避开 1，x^T 失败，中间每一层三次幂也都避开 ±1。这里对接的是平方幂公式，尚未对接其取因子程序。

以上是两种备选路径，不能相加。它们都允许额外的廉价拒绝。Miss 只约束整除总指数的指数，不能据此认定任意二进制扫描的所有中间值都无法提前退出。

## 真实双栈时限

[SingleBill](../tools/e3/SingleBill.lean) 使用 LucasPair.charge 和旧 Clock.too_many。令 N = limbs b 16384，D = (12K+8)N+4。旧三轨平方一次 ND 条，新双轮合并一次 ⌈N/2⌉D 条，控制带等费用另计。1804 次新平方足以覆盖 902 次旧平方的下界。两条路线的首次投影指数 E 都至少为 3^(4t)，普通二进制实现从最高位之后仍需至少 4t 次平方。一般的未约简加法链到达 E 的索引 j 也至少为 4t，但不能把所有操作自动计成全宽平方。

no_remaining 的实付假设为 j·⌈N/2⌉D ≤ J.steps n z。若同一到达字确实满足该式，固定余量 c ≤ b 时就与下式冲突。

    Dispatch.fixed K b + J.steps n z + 1 ≤ CM.V b + c + WordScan.width b

obstruction 把这个条件接到给定门禁类上的无界族。只要每次都实际支付上述费用，任意固定余量都无法补救。低宽、跨轮合并、指数约简和额外提前终止须另计。此处没有把读带、分解、认证、转换、乘法、比较或退出的估计虚加为下界。

## 可以直接采用的早拒绝

[SingleWheel](../tools/e3/SingleWheel.lean) 的 Wheel.attach 接收任意现有 Dispatch.Job。固定正轮模数 m，用 Frame.Watch.extract 在恢复帧做一趟往返，有限控制按余数判断 gcd(m,n) = 1。非互素时直接 halt false，A 保留原帧，B 和整数带为空。Replay.Runs.halt 允许保留帧。互素时原样交回给后继。Wheel.finite 给出有限控制，Wheel.preserve 保留所有 p > m 的素数逐字结果。要把命中作为合数证据，须保证 n > m，例取 m=65537 对这里的位数门槛足够。

* 命中后继精确 (20K+8)N+4 步，至多 26b。终止按 ExactWindow 另计末尾 1。Wheel.remaining 和 Wheel.deadline 在任意非互素的大输入上证明零加性余量，覆盖前筛已拒绝的字。
* 若 65537 | m，Wheel.caught 和 Wheel.resolved 在本族给出上述结论。此时所述超时下界的实付假设失效。漏筛则每字额外付 (20K+8)N+4，再加原 J.steps。整机时限和 F 重试费用都须重算。
* 给 E0a 与 E0c 的建议是将需要的固定因子并到已有常模数扫描，或在允许重编前端时考察 Frame.Watch.combined。本轮独立后继已全额收费。固定控制表的大小会随模数增长。尚未证明所有大奇合数的 E3，也未证明新表在所有素数上满足 F。

## 云端复验

工作目录 `${WORKDIR}`，Lean 4.36.0。独立 view11 继承上一轮 view10w 的基础库。欧筛依赖使用 R0034 的 RaceStripProbe、Row、Ladder、Scan、Criterion、Choice、SingleStrip、StripPower，先前工作快照与提交归档逐文件相同。另载入同一提交的 FrameWatch 和 FrameDigest。pair11 取 R0035 的 LucasSweep、LucasWatch、LucasPair。上述依赖均以三项严格选项编译和 leanchecker -v 重放。避免与旧命名空间的 RaceStripScan 混装。

```bash
cd ${WORKDIR}
export TMPDIR=$PWD/tmp XDG_STATE_HOME=$PWD/state XDG_CACHE_HOME=$PWD/cache
p=${WORKDIR}/rootfs/opt; export PATH=$p/lean/bin:$PATH LEAN_PATH=$p/mathlib/lib LEAN_NUM_THREADS=4;
E3_LOG_DIR=logs/phase11 bash tools/e3/single-late.sh view11/.lake/build/lib/lean pair11/lib
```

2026-12-13 已从本地提交 `R0209` 的九份运行文件归档 `e3-final11.tar` 重建。归档 SHA-256 为 `原校验值已省略`。八个新增模块均通过严格编译和独立内核重放，47 项公理检查仅允许 propext、Quot.sound、Classical.choice。最终日志位于 `logs/phase11/single.ooBC3H0L`。云端检查点 `${WORKDIR}/checkpoints/phase11/verified` 的 SHA-256 为 `原校验值已省略`。在上述工作目录运行以下命令复核。

```bash
sha256sum --quiet -c checkpoints/phase11/verified
sha256sum --quiet -c logs/phase11/single.ooBC3H0L/SHA256SUMS
```
