# E0a 探索分支接入奇数重放后端

[总览](E0a.md) · [阶判据](E0a-power.md) · [短随机字](E0a-packet.md) · [预排列乘积](E0a-machine.md)

## 接线和责任边界

`BitRace/Replay/*.lean` 与 `BitRace/ReplayRace.lean` 直接沿用协作者 `R0078` 的重放器。`BitRace/EF/ReadCost.lean` 将 `bits_join` 公开以便复用。除前述可见性外，既有拆分、冻结命题、机器及计费规则保持原样。`BitRace/Replay/Composite/` 是与 E3 共用的数论模块。

[OddCredit.lean](../BitRace/EF/Criterion/OddCredit.lean) 在同一台编译好的机器上得到旧 `ReplayTiming`，再直接使用实际分支树。低位为 1 时，奇数后端接到 `n.bits.tail`、两空栈。令 $T$ 为这一后端的树。核心时钟包括停机。

| 路径 | 制证费用 | 核验费用 |
| --- | --- | --- |
| 奇数完整叶 $z$，成功或失败 | $T.time(z)+1+\lvert z\rvert$ | $T.time(z)+2$ |
| 完整成功叶后追加一位 | 不属于完整随机叶 | 同样的 $T.time(z)+2$，拒绝 |
| 真前缀或其他证书 | 不属于完整随机叶 | 受某一完整叶支配 |
| 偶合数、零 | 不需要为 F 付费 | 所有证书至多 5 步 |
| 2 | `OddPlan` 的固定成功分支，读取一位选择 | 不在竞速起点内 |

这里的 $+2$ 包括首次整数读取与证书末尾检查。`reject_iff` 将预算内拒绝串的上界等价地换成全部叶的上界。`tail_cost` 给出一位延长的严格等式。`credit_iff` 把 $1<\mathrm{credit}(U,T)$ 展开成所有叶（含失败）加权费用小于 $U$ 乘接受质量。若所有叶都满足 $T.time+2<V$、$2\lvert z\rvert\le b$，且成功质量至少 $1-1/(2b)$，则 `near_limit` 给出严格正余量。用到的只有 $V+b\le U$ 和 $U\le b^2$。不依赖事先得到 D 或 F。

## 两字分支

[OddRoute.lean](../BitRace/EF/Criterion/OddRoute.lean) 的 `source_profit` 把概率论与数论接在了一起。取固定 $k\ge2$，$z=\lceil b/(4k)\rceil$，若已选、已认证素数 $q\mid p-1$ 且 $q\ge(2^z)^{k+2}$，则令 $u=(p-1)/q$。两字的参数沿用 `Sampler.thresholds`，读取顺序与 `Sampler.tape` 一致。第一个命中的素数候选若有合格的投影，则后端必须在该串上完成。无命中或坏投影的输入允许转到其他分支，只要整个树仍符合该定理的长度及时间前提。`reserved` 证明全零字对一定不属于好字对，可以留给特别路径。这个选择本身极罕见，不能单独支撑 F。

[Compact.lean](../BitRace/EF/Criterion/Compact.lean) 的 `Evidence` 由素性、分解、阶见证和 `Screen` 组成。先试平方界，然后试立方界和一次判别式。两者都不满足时，再试两个判别式和整数盒。实际 `ShortPacket` 的索引为 `Fin (k - 6)`，省掉原来的最高四段。`prime_iff_screen` 是给定足够大素数幂时的等价定理。

`odd_frozen` 的 `take` 是程序实际选择该分支的谓词。对选中的大素数，须给 `Source`、`Routes` 和长度界。其他大素数仍须证明真实后端的收益，包括没有大因子、有因子但无法快速取得、或采用其他判据的情形。所有奇数的每次接受都须有证明，成功选择必须非空。1 必须拒绝，`backed_prime` 与另一分支的可靠性都排除了对 1 的接受。小素数还须有成功选择和预算内证书。全域有限运行来自传入的固定 `OddPlan`。本归约没有构造符合上述计时的完整控制器。

若另做一位随机选择的两套确定性检验，公共前缀 $A$ 只收一次、直接分支记为 $L,R$，首次拒绝的真实续算记 $W$。核验条件为 $A+\max(L,R)+3<V$（按协作者 `R0079` 的 [Fallback 口径](Fallback.md)）。续算的栈状态和被消费的输入要按实际机器计量。两个内部仍会抽样的程序不能直接套此式计算 F。

## 用两个控制位省掉一半的乘积列

[Overflow.lean](../BitRace/EF/Criterion/Overflow.lean) 和 [Guarded.lean](../BitRace/EF/Criterion/Guarded.lean) 将单轮扫描末端携带的信息用于真乘积判定。令 $\beta=2^K$、$N=\lceil b/K\rceil$、$M=\beta^N$。两个标识分别是 $M\le \beta^i y$ 和 $M\le(x\bmod\beta^i)y$。下一轮，前者并入移出最高列的非零信息。后者并入本轮进位和“上一轮已移出非零高位且本轮乘数非零”。两位都不能被重新清零。`carry_tail`、`backup` 和 `terminal` 保证，最后低位比对相等且未溢出当且仅当 $xy=z$。这一步只要求 $x,y,z$ 分别小于 $M$，不要求事先知道乘积大小。

`compiled_guard` 给出一个固定控制器和地址，覆盖所有 $N>0$、所有合法初始帧、所有栈底与所有时钟。恰好 $(16K+8)N^2+4N+1$ 步。此处仍以排好列为起点，另计装载。它判定一个整数等式，不能直接把它当作输出约化余数的模乘器。

## 云端复验记录

独立盘 `${WORKDIR}`，输入 `inputs/e0a-odd.tar`，SHA-256 为 `原校验值已省略`。在 `work/` 依次用 `lake build`、三项严格选项编译 `BitRace/EF/Criterion.lean`，并执行 `bash tools/bit-race-d3/check.sh --replay`。209 构建项完成，审计 102 模块、3,208 个声明、8 个独立核对定理，仅有 `Classical.choice`、`Quot.sound`、`propext`，重放 103 项。检查点 `checkpoints/odd.sha256`、`checkpoints/odd-audit.sha256`，日志 `logs/build-odd.log`、`logs/strict-odd.log`、`logs/replay-odd.log`。
