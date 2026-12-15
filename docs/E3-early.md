# E3 · 底数 2 通过后的结构早拒与批量试除边界

主入口为 [BlockBank](../tools/e3/BlockBank.lean)，命名空间 `BitRace.Replay.Composite.Early`。沿用 [0874438 对齐的复位帧和选中字](E3-selected.md)。记 b 为 n 的二进制位长，K=16384，N=⌊(b+K+1)/K⌋，M≥131072。

## 一次往返检查 360 种块长

对 2≤h≤361 识别

    (2^h−1)n+1 = 2^t。

[Early.sound](../tools/e3/BlockShape.lean) 给出安全拒绝条件。只要 h²<b，命中即可拒绝整数，不依赖底数或证书。由 2^h−1 整除 2^t−1 得 t=hr，且 n 是 r 个以 h 位为间距的 1 组成的几何和。位长迫使 r>h。取 D=2^r−1，则 2^h−1<D<n 且 D 整除 (2^h−1)n。若 n 为素数，D 与 n 互素，会推出 D 整除 2^h−1，矛盾。保护界不能随意去除，素数 73 在 h=3 时也命中。

在真实大奇数上 t≥K。检查最低一列 v=n mod 2^K，任何可能命中的 h 必须满足

    (2^h−1)v ≡ −1 mod 2^K。

v 为奇数，乘法可逆。候选系数在 [1,2^K) 内互异，所以至多一个。没有候选时默认检查 h=2，也不可能误收或误拒。首列选择与第一次乘加合并，随后每列只传一个进位和低列中置位数为零、一个或多个的信息。最后一列之后仍计入余下进位。[chosen、auto_iff](../tools/e3/BlockSelect.lean) 和 [result](../tools/e3/BlockAuto.lean) 证明与全表逐项求或一致。

* `bank J hm` 是一个 `Dispatch.Job`，从 `Frame.ready` 和空整数带、空另一栈开始。未命中保持原帧转入 J。对所有达到 M 的素数以及所有字，`keeps` 保持原布尔值。独立安装每条到达路径都多付 D₀=(20K+8)N+4 条，未命中后继总费用为 D₀+J.steps。
* `stops` 对命中的大奇数证明后继为 false、恰付 D₀≤26b，以及含共同前端的 `core.Deadline n 0`。此处后继费用不含前端，不把未执行的模幂列入。先走 Octant 再用该筛时，选中门禁的八步仍按 Trial 口径另计一次。
* `fuse_auto` 是另一条真实 Runs。从 `sheet e d N 0 y n t 0 X` 恢复为 `Frame.ready`，要求 n>1 且 n,t,X 均装得进 N 列。原比较 t=X 和结构命中位同时交付，费用仍为这同一趟 D₀。给 E0a 的建议是恢复时同时观察 n，命中时和原低阶失败共用拒绝出口。给 E0c 的计时接口是任意两栈底、任意后续树的 `fuse_auto`。本轮尚未把它替换进 Focus.Engine 的整张表，不能从独立版时钟中直接减去一次扫描。
* `cabinet_finite` 证明后继控制类型有限。`tracker_size` 给出新选择器状态数 1+256∑(2^h)<2^370，求和范围是 2 到 361。这里统计状态，未计外层扫描和后继。固定表规模很大，未生成物理查找表。此模型在固定列上的转移按冻结指令收费。

若只需一个 h，可用 [screen](../tools/e3/BlockJob.lean) 和 [fused](../tools/e3/BlockFrame.lean)，单路版本还允许更大的固定 h，须相应提高 M 以满足 h²<M。

## 同一输入与同一标记字

固定任意奇 h≥3。取任意大的素数 r>2^h，满足 r≡1 mod φ((2^h−1)h)，令 n=(2^(hr)−1)/(2^h−1)。[strong](../tools/e3/BlockStrong.lean)、[family](../tools/e3/BlockFamily.lean) 给出以下结论。

1. n 是奇合数。由费马小定理和欧拉定理分别得 r 和 h 整除 n−1。hr 为奇数且整除 n−1。每当 n−1=u·2^s 时，hr 整除 u，所以 2^u≡1 mod n。底数 2 强测试在奇部投影已得正一，之后的连续平方实走零次。LucasStop 的正下标循环不适用于这个起点，仍须支付实际投影与起点比较。
2. 每个素因子 p 上，2^h 的阶为 r，故 p>2r。所有 2≤d≤2r 试除失败，且 b≤hr。任意预先固定的试除表都能避开。此处没有推出避开 b² 试除表。
3. [Liar.live、selected](../tools/e3/BlockReach.lean) 对充分大的同一 n 给出八类各自的单位字。实际标记 X 与解码 a=X·R⁻¹ mod n 均与 n 互素，R=2^(KN)。每类尝试 cY 与 (c+64)Y 两个标记。若都满足 a^12=1，消去共同单位后会强迫两个不同且小于 n 的十二次幂相等。故有真实 `Dispatch.reached` 的字，也适用于依赖最低列的 `Octant.Target`。未声称它们会进入 q=3 的 Half 分支。
4. [killer、escapes](../tools/e3/BlockResult.lean) 分别证明单路命中和任意有限块长表的局限。若 k<h 且 n≥2^h，两种命中值的比会是一个严格介于 1 与 n 之间、又模 n 同余于 1 的二幂，不可能。把 h 选得超过表的上限即可得到同时逃过该表、固定轮筛、底数 2 强测试且有到达选中字的任意大合数。`survives` 已特化到上述 360 路程序。没有推导这些漏筛字的后继必定超时。

## 批量试除的另一条边界

本段使用 [Interval.family](E3-interval.md) 的另一族，避开 2 到 2^⌊b/53⌋，可被底数 2 费马筛截住。两族的最坏费用不能相加。

[WheelBits](../tools/e3/WheelBits.lean) 证明 b≥131072 时，b² 以内素数的乘积位长超过 0.9b²，且 b²≤2^⌊b/53⌋。[WheelTrace](../tools/e3/WheelTrace.lean) 由 Runs 逐条数两栈 put 指令，初帧和全部写入构成 history，已擦除的位也计入。若正整数批次乘积覆盖所有这些素数，令 L 为各批次完整二进制位数之和。在 c≤b 且满足 Remaining 时，

    4·(|history|+1) < 3L。

[WheelLimit.batches](../tools/e3/WheelLimit.lean) 使用明确的 `Listed` 前提，即各批次低位在先的位串拼接成 history 的子序列。若每条符合固定轮筛、三幂提取门槛及无小因子条件的选中到达路径都如此写出，任意固定加性余量 c 下存在超时合数。即使分批写完立即擦除也受约束。此结论不排除复用、压缩或只维护模 n 的值。`roll_test` 证明逐次模 n 累乘后只需一次互素判定，`no_hit` 核对该族不会命中。尚无这个滚动版本的完整双栈计时。

## 云端复验

工作目录 `${WORKDIR}`，固定 Lean 4.36.0。lib/tools/e3 链接上一轮 `work17/logs/phase17/selected.build/lib/tools/e3` 的依赖。脚本在全新输出目录重建本轮模块，逐个调用 leanchecker，并审计声明只使用标准公理。执行如下命令。

```sh
set -eo pipefail
p=${WORKDIR}/rootfs/opt; export PATH=$p/lean/bin:$PATH LEAN_PATH=$p/mathlib/lib LEAN_NUM_THREADS=4;
E3_LOG_DIR=logs/phase18 bash tools/e3/early.sh lib ../pair11/lib | tee logs/phase18/summary
python3 -IB tools/e3/early_checks.py 2>&1 | tee logs/phase18/regression
```

[回归脚本](../tools/e3/early_checks.py) 对照 110592 次逐列乘加、4096 次滚动乘积，另检查 360 个块长、越界块长 362 及 361 个保持低列的高位扰动。两个大样例均为 N=9，原标记宽度 w=1+⌊3b/8⌋，八类可分别取下标 0 到 7，独立筛的后继均为 2949196 条。

| h | r | b | w |
|---|---|---|---|
| 3 | 43717 | 131149 | 49181 |
| 5 | 26641 | 133201 | 49951 |

大样例通过 hr 整除奇部及模 n 的周期核对底数 2。小样例 h=3，r=13 另直接执行奇部模幂。脚本的时间没有充当冻结机器的指令数。

本地提交 `R0162` 的 14 份 Lean 源码和两份脚本与云端逐字节一致。14 个模块严格编译和内核重放通过，54 项公理检查通过。重放目录为 `logs/phase18/early.KgGKKute`，回归日志为 `logs/phase18/regression`。归档 `../e3-final18.tar` 的 SHA256 为 `原校验值已省略`。检查点 `checkpoints/phase18/verified` 的 SHA256 为 `原校验值已省略`。

```sh
sha256sum --quiet -c checkpoints/phase18/verified
sha256sum --quiet -c logs/phase18/early.KgGKKute/SHA256SUMS
```
