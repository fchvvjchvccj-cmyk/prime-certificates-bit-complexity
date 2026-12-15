# 固定开销消除定理与本轮分工

[协作入口](../BitRace/Handoff.lean) · [费用定理](../BitRace/Budget.lean) · [原题](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race)

## 先用这个目标

**母题与下面的条件双向等价。** 存在同一对正确的固定机器、一个起始位数和一个与输入无关的自然数 $C$，从该位数起同时满足

$$
G(p)\le U(b)+C,\qquad v(n,w)\le V(b)+C.
$$

左式要求所有 $b$ 位素数。右式要求所有 $b$ 位自然数和所有预算内字符串。D 对核验机的停机和可靠性仍要求任意长度。等价定理为 `BitRace.StackSaving.frozen_iff_constant`。证明允许重新编译成另一对固定机器并提高起始位数，未修改原题的严格不等式、位编码或机器指令。

**限制**　$C$ 可以依赖固定程序，不能随 $b$ 增长。不能从单独的 $O(b^2)$、多项式时间，或一个增长的误差项推出原结论。还需要实际构造满足上式的候选。

## 交接给双方

- **E0a 与 E3** 共同冻结核心和候选后，E 端交付正确性证明与 `Handoff.E3 P.M c₃`，包括奇合数最慢拒绝和边界证书。
- **E2 与 F** 我方对同一个候选证明 `Handoff.E2 P.M c₂` 和 `StackSaving.WeakF P.M cF`。可分别使用不同的固定常数和起点。
- **合并** 对重放核验，`Handoff.Replays` 给出每个证书的回答标志和时钟。此时 E2 的拒绝界涵盖素数接受路径。任意核验机则需要 `Handoff.PrimeTime`，覆盖素数上全部证书。

```lean
import BitRace.Handoff
open BitRace

example (P : EF.Candidate) {T : ℕ → Replay.Tree} {a b c : ℕ}
    (eq : Handoff.Replays P.M T)
    (e2 : Handoff.E2 P.M a) (e3 : Handoff.E3 P.M b)
    (f : StackSaving.WeakF P.M c) : D3.Frozen :=
  Handoff.frozen_of_E2_E3_F P eq e2 e3 f

#check StackSaving.frozen_iff_constant
#check StackSaving.generator_of_weak_parts
#check Handoff.TwoTests.F_from_E2
#check Handoff.TwoTests.frozen_of_short
```

对[公共前缀方案](Fallback.md)，第一条拒绝的素数只需检查 $L+W\le\max(L,R)+2b+C$。由 E2 的加性误差 $a$ 和 $U-V\ge 2b-125$，得到 F 的加性误差至多 $a+C+124$。若第一条没有影响第二条要读取的数据，则 $W=R$，条件简化为 $\min(L,R)\le2b+C$。

## 为什么固定开销可以消除

### F · 成功路径至少省一步

1. 若一条成功路径从未操作工作栈，则所有随机位都可作为有限状态转移的选择。由前缀码总权重为 1 和 Kraft 不等式，任意耗尽随机带并停机的字都属于声明的随机叶，不能把额外的成功路径排除在 D 的要求之外。
2. 对有 $N$ 个状态的机器，从 $\max(3,N+1)$ 位起，若存在这样的成功路径，沿其读整数的过程就有两个位置的控制状态相同。保持最高位 1 不动，重复中间的非空低位块。模奇素数 $p$ 时，拼接一个固定块给出的仿射变换可逆，因此经过若干次重复后余数回到重复前的值。得到一个更大的 $p$ 的倍数也可被接受，与 D 矛盾。见[重复块](../BitRace/Replay/Pumping.lean)和[成功路径](../BitRace/Replay/Flat.lean)。
3. 第一次栈操作前两个栈都空。首个弹栈结果已知，首个压入位可保留在有限控制中作为虚拟栈底。把其后继指令放到这个位置，余下每条指令精确模拟。见[编译器](../BitRace/Replay/Shortcut.lean)。成功叶至少早停一步，失败叶不变慢，输出和随机叶均不变。加权总成本至少减少一次成功概率，除以成功概率后期望至少省 1 步。
4. [save_bounded](../BitRace/Replay/StackSaving.lean) 给出显式代价。要保证省下 $d\ge1$ 步，新表的状态数为 $10^d N$，起点可取 $\max(3,10^{d-1}N+1)$。消去 $C$ 并取得严格不等式需要 $d=C+1$。这是存在性结论，实际部署时应先看表大小。

若只消除制证端的常数，核验程序、回答、时间、随机叶和输出均保持不变。F1、F2、F3 可采用同一份旧候选数据，把严格的费用结算放宽到 $D\le\rho(U+C-S)$，并要求 $S\le U+C$。

### E · 恶意证书也必须限时

拒绝时可能不读完整数或证书，不能直接搬用素数路径结论。固定整数后，不操作工作栈的前缀只需记录程序计数器、未读整数后缀、证书结束标记是否已经读到。总共至多 $2N(b+1)$ 种状态。若一个足够长的前缀仍能继续，[有限状态递推](../BitRace/Replay/Live.lean)证明可以让它再走一步，而且存在长度不超过新步数的证书迫使该次运行尚未停机。

当 $b$ 足够大，$V(b)+C$ 超过该状态数，且落在证书预算以内。因此达到最坏上限的执行不能全程避开工作栈。使用相同编译器就能将统一上界降低 1。重复有限次消除验证开销，生成端保持不动。见[核验端证明](../BitRace/Replay/VerifierSaving.lean)。

## 更容易套用的费用公式

取 $\ell=\mathrm{size}(b-4)$，减法按自然数截断。[SharpCM](../BitRace/Replay/SharpCM.lean) 给出

$$
2b^2+15b+27\ell\le 3U(b)+9314,\qquad
2b^2+9b+18\ell\le 3V(b)+8876.
$$

两式在 $b=61\cdot2^j+3$ 同时取等，包含 125、247、491 等位数。因此这两个特定表达式的常数不能再减。若有固定常数 $C$ 使 $3G\le2b^2+15b+27\ell+C$ 和 $3v\le2b^2+9b+18\ell+C$，可用 `frozen_of_envelopes`。这是方便的充分条件，未声称每个位数的最低费用都等于该公式。

若上界不含上述对数项，即 $3G\le2b^2+15b+C$ 且 $3v\le2b^2+9b+C$，`Handoff.same_pair_of_affine` 直接让原程序在较大起点达标，无需扩展控制表。

## 随机核心的直接省步选项

[延迟写出](../BitRace/Replay/BufferBound.lean)将最后 $d$ 个随机位保存在有限控制中，容量编译前固定。成功时按原顺序写完，失败时丢弃尚未写出的部分。每个失败叶少写 $\min(d,|z|)$ 位。成功输出和耗时、概率、核验机均不变。

若只暂存 1 位，成功概率为 $s>0$，每次成功的期望成本精确降低 $(1-s)/s$。原来恰好持平、且确有失败可能的输入可严格获胜。该方案与公共前缀续算是两种独立实现，不能将两项节省直接相加。

## 复验

```sh
lake build
lake env lean tools/bit-race-replay/CheckBuffer.lean
lake env lean tools/bit-race-replay/CheckShortcut.lean
bash tools/bit-race-d3/check.sh
```

本阶段独立审计将 `frozenConstant`、`frozenGeneratorSlack`、`frozenTeam` 和 `frozenTwoTests` 直接对照冻结的 Goldbach 命题。`checkedStackSaving` 核对状态数和阈值，`checkedEnvelope` 核对整数系数，`checkedBuffer` 核对一次成功前的期望节省。回归文件分别覆盖缓冲区容量 0、1、2，虚拟栈底之上的压栈和弹栈，空栈弹出，生成与核验两种模式。
