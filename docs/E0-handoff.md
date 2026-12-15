# 给 E 端的交接 · 三个准备任务可以省到哪里

项目为 [L-prime-certificates-faster-uniform-bit-race](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race)。本页对应[协作者的 E 拆题文档](worklog/2026-12-12-bit-race-e-split.md)。所有新定理都在 `BitRace.Replay` 下，统一导入 `BitRace.ReplayRace`。

**最值得先做的事是判断候选能否快速拒绝大奇合数。** 固定核心之前，可以先对最慢路径计数。对采用下述重放编译器的方案，E 端可直接复用控制表、时钟、异常串和偶数处理证明。

| 准备项 | 可以省下的工作 | 仍需交付 |
| --- | --- | --- |
| E0a · 可靠判据 | 可以使用已证明的判据作数学参照。F 的正收益自动给出大素数的成功路径。E 还给出大输入的证书长度上界。 | 给出固定的有限控制核心。在实际成功路径上证明素性和选择串非空。处理阈值以下的正确性。 |
| E0b · 重放核验 | 采用 `Replay.Cmd` 后无需重写制证和核验两张表，也无需另证随机叶分布、首次计时、截断和额外尾串语义。 | 给出核心表和入口，证明它对每个输入产生完整有限树。也可以用 `Account.Rules` 自动导出有限展开。 |
| E0c · 精确时间 | 两栈操作和整数读取可合并按确定性指令计数。重放只需控制拒绝路径，E2 和 E3 已蕴含 E1。偶数分支可固定在五步内。 | 使用同一核心证明剩余路径的严格上界。尤其不能漏掉最后才失败的奇合数和素数上的恶意串。 |

## 1. 为什么能省掉单独的 E1

这个结论依赖[本分支的编译方式](../BitRace/Replay/Core.lean)。普通核验器可以在确认串尾后单独执行很长的接受分支，故不可推广到所有核验程序。

- 对每个完整叶 $z$ 及任意后缀 $d$，核验时间恰为 $t(n,z)+1$。后缀非空时一律拒绝。
- 若 $c$ 是 $z$ 的真前缀，核验在读不到下一位时转到拒绝停机，时间至多 $t(n,z)$。
- 若完整叶长度小于静态预算，在它后面加一位即可得到预算内、同耗时的拒绝串。控制拒绝串的时间便能控制这个叶子。
- 若完整叶长度达到或超过预算，截取预算减一位的前缀。它会被拒绝，但仅读完该前缀就会使核验超出 $V(b)$。因此在满足拒绝时限的机器里不会出现这样的完整叶。

这给出[两条重放时钟定理和 E2、E3 等价式](../BitRace/Replay/Timing.lean)。`verifier_iff_E23` 允许 E2、E3 各有独立起点。用合取式看总任务即可，不应逐项宣称“成功叶等于所有接受串的耗时集合”。

协作提交 `R0013` 和 [`R0014`](worklog/2026-12-12-bit-race-e-replay.md) 发布了 E 的两份说明，未包含文档所述的 `R0015`。本分支的 `replay_timing` 直接给出两条公式，不预设未公开的 `EF.ReplayTiming` 字段顺序。

[总装文件](../BitRace/ReplayRace.lean)还分别给出了三条独立结论。

- `cut_cost` 证明任意真前缀都被拒绝，且 $|c|+2\le v(n,c)\le t(n,z)$。下界使用了实际读取证明。
- `primeReject_iff_all` 单独证明了这种重放程序的预算内 E2 与不限长度 E2 等价，不需要 E3。
- `verifier_iff_all_E23` 直接支持对拒绝串不限制长度的 E2 和覆盖所有串的 E3。两组定义都保留独立起点。

## 2. 扣掉所有偶数，保留奇数路径

[OddPlan](../BitRace/Replay/Guard.lean) 读取低位在先的整数串，空输入表示 0。首位为 0 时最多再读两次，将 2 与其他偶数区分。2 单独消费一枚随机位，两种选择都接受，证书长度为一。其他偶数对任何证书最多用五步拒绝。`OddPlan.even_limit` 给出时间公式，[解释器测试](../tools/bit-race-replay/CheckReplay.lean) 直接代入 `BitRace.run`。

若原核心第一条指令读整数，`OddPlan.reuse_read` 证明新程序在每个奇数上保留原执行树。若原程序先做别的工作，必须计入首次低位读取，不能自行减一步。1 也是奇数，必须正确拒绝。

[OddPlan.frozen](../BitRace/Replay/Preparation.lean) 把整个题目化成下列充分条件。设从 $m\ge65$ 起比较速度，$T_n$ 是已读完首位之后的奇数核心。

1. 对所有奇数，每次接受都推出素性，且选择串非空。低于 $m$ 时还要证明成功串不超预算。
2. 对低于 $m$ 的奇素数，至少给出一条成功选择。
3. 对从 $m$ 起的每个奇数，所有预算内且被拒绝的串满足 $T_n.\mathrm{time}(c)+2<V(b)$。两步分别用于读首位和检查结束。
4. 对从 $m$ 起的奇素数，F 端证明 $\mathrm{credit}(U(b),T_n)>1$。右边的 1 用来偿还最初的低位读取。该条件同时推出成功选择存在。

不能先假定 `GeneratorCorrect` 来得到第 4 项，再反过来用第 4 项证明完整性。应直接证明树上的收益不等式。

## 3. 不展开指数多的选择串

[Account.Rules](../BitRace/Replay/Local.lean) 提供另一条入口。对输入和每个可达配置指定不变量、剩余核心步数上界 $H$ 与剩余收益下界 $J$。它们是证明用的函数，无需让双栈机计算它们。所有后继须保持不变量。

| 指令 | 步数条件 | 收益条件 |
| --- | --- | --- |
| 停机 | $H\ge1$ | 成功时 $J\le R-1$，失败时 $J\le-1$ |
| 整数读取或栈操作 | $H\ge H'+1$ | $J+1\le J'$ |
| 选择位 | $H\ge1+\max(H_0,H_1)$ | $2(J+2)\le J_0+J_1$ |

成功停机还要给出可靠性和格式条件。按 $H$ 作一次归纳，`Account.realize` 同时构造有限树、证明最坏时间和期望收益。这里的时钟包含核心停机。整机入口 `frozen_of_rules` 要求大输入初始 $H+1<V(b)$、$R=U(b)$，所有素数的初始 $J>0$。小输入允许单独选取 $R$ 以证明存在性。该入口处理完整程序，不能再扣一次首位读取。

## 4. 对接清单

```lean
import BitRace.ReplayRace
open BitRace.Replay

#check Plan.gen_fuel
#check Plan.ver_fuel
#check replay_timing
#check verifier_iff_E23
#check verifier_iff_all_E23
#check primeReject_iff_all
#check cut_cost
#check instruction_count
#check OddPlan.reuse_read
#check OddPlan.frozen
#check Account.realize
#check frozen_of_rules
#check frozen_of_E23_F123
```

- 从头设计新核时，先用任意有限类型实现 `K : S → Cmd S`。不要把随输入改变的表当作固定控制表。
- 优先给出一个完整的成功路径和一个最迟失败路径。先核算必须发生的读写、分支和停机，再决定是否投入形式化。
- 若保留已有 `UniformPair.Cmd` 轨迹，可用 [TwoTests](../BitRace/Replay/TwoTests.lean) 及[廉价失败归约](../BitRace/Replay/Reduction.lean)。只要两套充分判据合起来恰好覆盖全部素数，就不必要求任一套独自判定全部素数。
