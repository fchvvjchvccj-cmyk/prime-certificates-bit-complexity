# E0a　把可保留余因子扩至四分之一位，并核对全宽写回的重试代价

母题 `L-prime-certificates-faster-uniform-bit-race`。本地独立分支 `研究版`，上一步 [双向判据](E0a-mirror.md)。本文的数值上界均按整数幂书写。例如 $u\le 2^k$ 包含等号，$u$ 的位长可能为 $k+1$。

## 可直接使用的结论

1. [TripleJob](../BitRace/Replay/TripleJob.lean) 的 `Dispatch.Job.block_triples` 保留原固定读入、低阶筛、复位帧、随机字和费用门槛。只需覆盖实际底数阶大于 $2^{\lceil b/2\rceil+\lfloor b/4\rfloor}$ 的字。原 `Job.Covers` 蕴含该条件。`ShortOrder.Prefix.Reuse.partial_block` 允许每个大素数上的认证分解 $p-1=u\prod l$ 留下 $u\le2^{\lfloor b/4\rfloor}$，曾用上界为 $2^{\lfloor b/256\rfloor}$。这里对列表中的每个元素仍要求素性，除 2 外要有可用的可靠认证。获得因子及其证明的真实程序仍缺。
2. [TripleCredit](../BitRace/Replay/TripleCredit.lean) 的 `Dispatch.fast_large` 不需要覆盖假设。在原标记抽样树上，仅假设素数 $p$ 的尝试总信用非负，已能找到一条高于上述新阶门槛、成功且有时间余量的实际字。
3. [ReuseBill](../BitRace/Replay/ReuseBill.lean) 的 `loses` 和 `no_weakF` 排除如下具体实现。每个可达、在素数上通过的字都实际执行了下述首个请求及必要回验的普通加法链，除去至多 $\lfloor b/13\rfloor$ 次免费动作，其余动作各花至少 $b$ 个互不重叠的步骤。此时即便不要求全体大阶字成功，均摊制证费用也不能达到带任意固定加法误差的目标。若还要求上述覆盖，则 `incompatible` 排除 $23T\le15b^2$，`no_replay_E2` 通过成功串追加一位排除重放的 E2。没有对不同判据、隐式余数、等价小指数或融合算法断言同一下界。

## 三个短字的乘积

取素数 $p$，$b=p.\mathrm{size}$，字长 $w$。允许任一单射正底数编码 $x< H=2^{w+4}$ 及公共非零域元素 $c$，实际研究对象为 $xc\bmod p$。令 $B=2^{5+2\,\mathrm{size}(b)}$，轻字满足 $\tau(x)\le B$。`rare_heavy` 以约数之和的初等计数证明，其余字的总数不超过 $2^w/(4b)$。`Light.cube` 及 [TripleCount](../BitRace/Replay/TripleCount.lean) 的 `groups` 给出轻字中阶至多 $2^D$ 的集合 $A$ 满足

$$
 |A|^3\ \le\ B^5 Q 2^D \tau(p-1)^3,\qquad
 Q=2^{\max(3(w+4)+1-b,0)}.
$$

按精确的阶 $d\mid p-1$ 分组。最大组至少有 $|A|/\tau(p-1)$ 项。两项乘出来的每个整数有至多 $B^2$ 种有序来源，所得整数再乘一项有至多 $B^3$ 种来源。三元乘积即使越过 $p$，记录除以 $p$ 的商以及缩放 $c^3$ 后的域中余数，仍可唯一恢复整数积。商小于 $Q$，余数属于 $X^d-1$ 的至多 $d$ 个根。所有约数计数仅用于证明，运行时无需计算。

令 $L,M$ 满足 $\tau(p-1)^L\le2^{M+b}$。`trade` 核对下式后，轻字中的坏字也少于 $2^w/(4b)$。

$$
 L(3(2+\mathrm{size}(b))+5(5+2\mathrm{size}(b))+D+\max(3(w+4)+1-b,0))+3(M+b)<3Lw.
$$

[TripleRoom](../BitRace/Replay/TripleRoom.lean) 与 [TripleWords](../BitRace/Replay/TripleWords.lean) 已证明以下两组显式参数。假设 $b\le3w+13$ 且 $2(w+4)\le b$。

| 起点 | $L,M$ | $D$ | 低阶字比例 |
|---|---|---|---|
| 2048 | 10, 447 | $\lceil b/2\rceil+\lfloor b/32\rfloor$ | $<1/(2b)$ |
| 131072 | 13, 8532 | $\lceil b/2\rceil+\lfloor b/4\rfloor$ | $<1/(2b)$ |

两个字长 $1+\lfloor3b/8\rfloor$、$\lfloor b/3\rfloor-3$ 都满足计数条件。实际装载器用前者，后者只验证了数学条件。2048 位的结果也没有自动降低其他机器部件的起点。

## 同一台机器和三类费用

从协作提交 `R0011` 取 `BitRace.ReuseOrder` 所需的标记、装帧、调度和复用依赖共 33 个文件。原 `Replay/Zero` 改为导入相同对象 `tools/e3/Zero` 的兼容入口。未修改冻结定义、重放指令或原前端的分支选择。

令 $K=16384$，$M\ge131072$，$w=1+\lfloor3b/8\rfloor$，$X=8(2^w+\mathrm{val}(z))+3$，$N=\lfloor(b+K+1)/K\rfloor$，$R=2^{KN}$。输入整数和随机字均低位在先。实际解释为 $g=XR^{-1}\bmod n$，无需计算逆元来装帧。前筛用指数 13 比较工作轨与原字，精确布尔值取 `Frame.reject`。素数上的大阶字必然放行，合数上的判定按实际代表比较。放行后 A 栈是 `sheet e d N 0 0 n X 0 X` 的有界列编码，整数带和 B 栈均空。`Job.run` 只能从此处继续，不能再取分解提示或新随机字。

以 $L=(20K+8)N+4$ 记一次整帧往返，$j=w+4$。真实装帧和前筛的共同费用为

$$
P=5b+8+N(5K+2)+j+1+(\lfloor j/K\rfloor+1)L+2(5K+2)N+2+(5N+6)L.
$$

下表适用于足够大的奇数。$T$ 为后继 `J.steps n z`，前筛命中取 $T=0$。制证栏为单次完整尝试，合数不要求成功。拒绝最长路径要对所有完整字取最大，短串由完整叶支配。

| 路径 | 核验含尾检 | 制证尝试含写出 | 已确定的限制 |
|---|---|---|---|
| 素数成功及追加尾位拒绝 | $8b+2w+P+T+10$ | $8b+3w+P+T+9$ | 追加位不改变时间，字长仍在预算内 |
| 素数失败 | 同左式，按失败字取 $T$ | 同上，全部计入期望 | 若覆盖新门槛，失败质量 $<1/(2b)$ |
| 奇合数拒绝 | 同左式，按所有字取 $T$ | 同上 | 必须拒绝每个字，不能假设大阶性质 |

公式来自 `Marked.Core.clocks`、`Dispatch.Job.work`、`Frame.cost`、`MontGuard.total_eq`。小于 $M$ 的输入由固定表处理，含 0 和 1。大偶数直接拒绝。两者在 `work` 中均为 $3b+2$。上表表达式还需真实的 $T$，未证明其上界。`three_generator` 按完整选择树付所有失败尝试。`three_frozen` 保留固定加性误差的移除步骤，`block_triples` 使用 $Q=69$，在每个达到后继的字上要求 $23T\le15b^2$。

## 为何只写一次全宽也不行

[ReuseFirst](../BitRace/Replay/ReuseFirst.lean) 的 `first_of_yes` 证明首个请求 $q\ge2$ 且 $q\mid p-1$。先求 $v=g^h$，$h=(p-1)/q$。若 $v=1$，则底数阶整除 $h$。若 $q=2$，则阶整除 $2h$，可能只查负一。若两者均否，成功必须有回验 $v^q$。在由底数出发、显式构造这些形式指数的普通乘法链中，回验连回原底数得到 $hq$。这不要求单条请求的幂值必为 1。允许任意共享、缓存和非单调标签。

令 $i$ 为动作数，则阶至多 $2^{i+1}$。新大阶门槛给 $i\ge D$。`many_writes` 对 $b\ge2048$、$C\le b$ 证明 $T\ge(i-\lfloor b/13\rfloor)b$ 已同时超过 $U+C,V+C,15b^2/23$。对成功路径和追加一位后的拒绝路径共用这一估计。此证明与 [请求大小方法](RequestBarrier.md) 的前提不同。后者仅凭指数清单和 $2mb$ 的真实费用即可，不要求回验按原底数接回加法链。

为检查没有覆盖假设的 F，设 $R_0=U+C$，完整尝试费用 $t_z$，每次至少付 $b$。令 $A$ 为成功且 $t_z<R_0+b$ 的叶。如果总信用非负，`Credit.fund` 给出 $b\le R_0\Pr(A)$。但 $R_0\le b^2$，故 $A$ 不能只包含质量小于 $1/(2b)$ 的低阶字。于是至少有一个真正的大阶成功字满足 $b+3w+\mathrm{work}+6<U+C$，与上述收费矛盾。即使人为丢弃其他昂贵字也不能挽救该实现。

## 云端复验

独立盘 `${WORKDIR}`。基线 `R0127`，本地源码树 `R0128`。Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。协作依赖单独严格编译的输入 `inputs/e0a-fframe.tar` 的 SHA-256 为 `原校验值已省略`，清单 `checkpoints/isof.sha256`。新模块另用 `lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` 编译。整包 `inputs/e0a-triples.tar` 的 SHA-256 为 `原校验值已省略`。

在 `work` 运行 `lake build`、严格编译 `BitRace/PrefixRace.lean`、`bash tools/bit-race-d3/check.sh --replay`。591 项构建、296 个模块的 8407 项声明、8 项冻结一致性、含审计入口的 297 次重放全部通过。公理依赖限于 `propext Classical.choice Quot.sound`。日志 `logs/{build,strict,replay}-triples.log`。独立源码快照 `triples-snapshot` 内用 `sha256sum --quiet -c ../checkpoints/triples.sha256` 和 `sha256sum --quiet -c ../checkpoints/triples-audit.sha256` 复核。
