# E3 短字编码、整段求阶与全宽扫描的限制

[研究总览](E3.md) · [九轨时钟](E3-machine.md) · [前一轮短字构造](E3-short.md) · [新版交叉证明](../tools/e3/BatchPath.lean)

本地代码提交 `R0169`，上接 `R0170`。命名空间省略 `BitRace.Replay.Composite`。下文用 $b=n.\mathrm{size}$，$w=1+\lfloor3b/8\rfloor$，$0\le i<2^w$。$p$ 在构造中是辅助素指数，讨论成功率时改用 $P$ 表示待判素数。

**结论**　首尾编码保留全部短字，素数上的可变阶失败比例至多 $1/(8b)$。但有任意大的奇合数和合法短字，能同时通过整数前筛、短字选择和主幂。面对 E0a `R0087` 的整段共享求阶，对任何有效整表及分组，返回标志为真，最终判据为假，幂内动作数 $c$ 满足 $b\le16\cdot2^c$。若每次均按固定块长进行全宽扫描，这些动作单独就能超过 $V(b)+C$，其中 $C$ 是任意固定常数。

这是指定算法和收费方式的障碍。对允许缩位、提前检测其他性质或共享不同动作内部工作的任意双栈程序，还没有全域下界。也没有构造出满足全域 E3 的可用后端。

## 共同的整数路径

[Spaced.lean](../BitRace/Replay/Composite/Spaced.lean) 定义
$$R(x,p)=1+x+\cdots+x^{p-1},\qquad (x-1)R(x,p)+1=x^p.$$
给定 $B\ge2$、偶数 $k\ge2$、$p\ge3$，取 $n=R(B^k,p)$。令 $t=B^{kp/2}$。$n$ 整除 $(t+1)(t-1)$，两因子均正且小于 $n$，故 $n$ 合成。`base_order` 证明 $\operatorname{ord}_n(B)=kp$。任何真约数至多 $kp/2$，相应幂严格落在 $(1,n)$ 内。若 $p$ 为大于 $B^k$ 的素数，则费马小定理和消去 $B^k-1$ 给出 $p\mid n-1$。

对指定的互素模数 $s$，选取任意大素数 $p\equiv1\pmod{\varphi((x-1)s)}$。先在 $(x-1)s$ 下计算，再消去 $x-1$，得到 $s\mid n-1$。轮模数中与底数共用的素因子由 $n\equiv1\pmod B$ 单独处理。这个论证保证位数无界，未声称逐个位数都有例子。

固定任意非零轮模数 $m$。[WideGap.lean](../BitRace/Replay/Composite/WideGap.lean) 的 `Spaced.guard m` 依次合并轮筛、稀疏位筛和交替位筛。以下各族都满足 $n\equiv1\pmod8$ 且 $n-1=F_2u$，$F_2=2^{v_2(n-1)}$，$u>1$ 为奇数。实际读带得到的 $F_2$ 和外给阶参数须分开。稀疏筛要求 $n-1$ 为纯二幂，交替位筛要求低三位为 101，两个筛都漏过。再令
$$S=(u-1)\bmod F_2+1,\qquad Q=\lfloor(u-1)/F_2\rfloor.$$
这些例子有 $4Q>S^2$，判别式为负，跳过开方。三种字方案各有自己的可达输入，不能把这条路径替换成此前阶 12 家族的最长开方路径。

| 短字规则 | 同一合数与实际底数 | 已证结论 |
|---|---|---|
| $a=1+i$，禁止前 $d$ 位全零 | $B=2$，$k=8s$，任意正奇数 $s$，末字 $a=2^w$ | `Spaced.family` 给出 $F_2=2^{8s}$。$b=k(p-1)+1$，$p\nmid w$，因此阶至少为 $p$。间距无界 |
| $a=1+i$，前 $d\ge7$ 位必须出现 10 | $B=6$，$k=8$，$a=6^j$，$j=3(p-1)$ 或 $3(p-1)-1$ | `Spaced.through` 给出 $F_2=256$，两候选中至少有一个可达。$b\le24p$ |
| 首尾编码，全部短字保留 | $B=3$，$k=8$，$a=3^j$，$j=3(p-1)$ 或 $3(p-1)+1$ | `Spaced.bookend_family` 给出 $F_2\mid p-1$，$b\le16p$，并提供编码原像 |

## 高位前筛与真实时钟

[Monotone.lean](../BitRace/Replay/Composite/Monotone.lean) 和 [PrefixTrace.lean](../BitRace/Replay/Composite/PrefixTrace.lean) 把前缀检查编进 `Dyadic.plan`。$d$ 是固定常数。先等第一个 1，再等第一个 0，有限控制记录两个剩余长度 $j,i$。既有后端之外只用 $d+1+(d+1)^2$ 个状态。等待期间每个选择位一条 toss，不读写工作栈，制证端复制该位另付一步。整数带已经耗尽，A 保留九轨的 $n,F_2,u$，B 空。后端入口可从 $j,i,d$ 恢复已消费的位，若要把它们写入工作栈，仍须付真实费用。

设 $K$ 为九轨块长，$t=\lceil b/(2K)\rceil$，$H=2Kt$，$A=b+27H+1$，$D=(9t+6)(36H+2)$。在上述判别式为负的例子上，`negative_miss` 给出实际工作费 $D$。未消费的证书尾部可任意选择。

| 路径 | 核验整机步数 |
|---|---|
| 整数固定筛命中 | $A+3$ |
| 负判别式后读满 $d$ 位，形状为 $0^*1^*$ | $A+D+d+3$ |
| 同上，等待中的串被截断，已读 $l<d$ 位 | $A+D+l+3$ |
| 出现 10，尚余 $i$ 个前缀位 | $A+D+d-i+T_{j,i}+2$，$T_{j,i}$ 计后端至停机，包含剩余前缀位的实际处理 |

`Monotone.fast` 对 $K\ge13764$、$b\ge\max(2K,24d)$ 的任意整数漏筛路径证明，若 $a^3\le n+1$ 或 $a$ 为二幂，任意尾串均在 $A+\mathrm{work}+d+3<V(b)$ 步拒绝。截断等待见 `short`，完整选择带的拼接与移交见 `whole`。这一步只拒绝一次尝试，不据此断言整数合成。

[PrefixBudget.lean](../BitRace/Replay/Composite/PrefixBudget.lean) 的 `exact_mass` 和 `exact_credit` 保留未删分支的同一后端。删去的 $d+1$ 个前缀原来各有一棵后续树 $X_j$。成功质量减量是 $2^{-d}\sum_j\mathrm{mass}(X_j)$，收益减量是 $2^{-d}\sum_j(\mathrm{credit}_R(X_j)+1)$。后者可能为负。质量减量至多 $(d+1)/2^d$，且有达到上限的树。不能因某分支罕见就忽略其在 E3 中的费用。

[PrimePath.lean](../tools/e3/PrimePath.lean) 直接证明高位在先的字编码单射。若后端在所有存活且满足 `LargeOrder.Pass` 的字上成功，$P$ 为 $b\ge2048$ 位素数，则一次成功概率至少为
$$1-\frac1{8b}-\frac{d+1}{2^d}.$$
$d$ 固定时最后一项不随 $b$ 消失。这个界本身不能保证紧贴预算的 F。

[GapWord.lean](../BitRace/Replay/Composite/GapWord.lean) 和 [SixPath.lean](../BitRace/Replay/Composite/SixPath.lean) 给出反例。若 $a-1$ 的前缀被删，则 $a$ 位于某个二幂以下宽度至多 $2^{w-d}$ 的区间。取 $a=6^{3(p-1)-1}$，有 $6a\le2^w\le24a$。若 $a$ 和 $6a$ 同时被删，对应两个二幂的比值严格介于 4 和 8，矛盾。两个候选均满足主幂，阶至少为 $p$，阶的立方至多为 $n$。

## 保留全部短字

[Bookend.lean](../BitRace/Replay/Composite/Bookend.lean) 改用低位在先。令 $t=i\bmod8$，$r=\lfloor i/8\rfloor$，取
$$a=(1+\lfloor t/3\rfloor)2^{w-1}+4r+1+(t\bmod3).$$
前三个随机位决定高两位和低两位，其余 $w-3$ 位原样放在中间。八种首尾组合各不相同。$2^{w-1}\le a<2^{w+1}$，$4\nmid a$，$b\ge32$ 时 $a^3>n+1$ 且 $a<n$。因此所有偶数底的二次及更高次幂都不可达。这个编码和前一节的高位筛是两套不同方案。

[BookendRate.lean](../tools/e3/BookendRate.lean) 的 `count` 用 E0a `Tuples.rate` 得到失败字数乘 $8b$ 不超过 $2^w$。`rate` 在所有应通过字均被实际树接受的假设下给出成功率下界 $1-1/(8b)$。`pays` 进一步要求成功叶的实际制证费用加 $b$ 不超过 $U(b)$，失败叶的费用不超过 $U(b)$，从而推出 `Tree.Pays`。这是计入全部叶费用的充分条件。三位查表可用固定控制，编入实际帧的首尾写入、其余位的装载和认证仍未构造成完整机器。

[OddGap.lean](../BitRace/Replay/Composite/OddGap.lean) 解决奇底数的自动二幂因子。令 $x=3^8$，去掉轮模数中的全部 3 得 $l$，用 $s=8l$ 选 $p$。借助 $R(x,2j)=(x^j+1)R(x,j)$ 和 $x^j\equiv1\pmod4$，归纳得 $2^k\mid R(x,j)\Rightarrow 2^k\mid j$。因此 $F_2\mid p-1$。由 $F_2^4<n$ 推得 $u\ge F_2^3$ 和负判别式。

[OddWord.lean](../BitRace/Replay/Composite/OddWord.lean) 的 `odd_image` 给出了每个 $[D,3D)$ 内奇数的原像，其中 $D=2^{w-1}$。取 $a_0=3^{3(p-1)}$。有 $a_0<2D$ 且 $D\le3a_0$，故 $a_0$ 或 $3a_0$ 可以精确选到。两者的指数均不被 $p$ 整除，阶位于 $[p,8p]$。这对同一个 $n$ 同时保证主幂通过和小阶门槛失败。

## 求阶版本、扫描费用和交接

[GapPath.lean](../tools/e3/GapPath.lean) 对接 `R0097` 的逐项共享树，沿用 `shared_order`，在主幂通过时有 $v.e=\operatorname{ord}_n(a)$。`scan_limit` 在六幂族给出 $b\le24\cdot2^{v.\mathrm{powers}}$。`wide_barrier` 和 `six_barrier` 分别对原全零筛和新前缀筛证明条件式 $\neg\mathrm{Handoff.E3}$。前提要求在指定漏筛合数及主幂成功的字上，存在一份实际后缀使对应后端时间至少为 $v.\mathrm{powers}\,b^2/M$，其中 $M>0$ 固定。该前提必须在同一台机器上证明。

[BatchPath.lean](../tools/e3/BatchPath.lean) 对接 `R0087`。对任意 `Cluster.certified T` 且 `valueOf T = n-1`，由 `descend_good` 知主幂通过时返回成功且 $a^{v.e}\equiv1$。$v.e$ 是 $n-1$ 的正约数，所以真实阶整除 $v.e$ 并给出下界。`descend_cost.cover` 给出 $v.e\le2^{v.\mathrm{powers}}$。最终拒绝由 `checkBatch_spec` 与 `LargeOrder.sound` 得到。这里没有证明整段树的返回指数在合数上最小，也没有指定最后一次拒绝一定发生在阶门槛。旧版的精确退出点不能沿用。

给 E0c 的费用口径如下。设 $J$ 为固定模乘块长，$N$ 为列数，$JN\ge b$。不要求 $J=K$。令 $c=v.\mathrm{powers}$。

| 项目 | 每次费用或约束 |
|---|---|
| E0a 预排单次模乘 | $(16J+8)N^2+4N$，需要交错帧、奇模及有效范围 |
| E0a 连续链的一个动作 | $(20J+8)N^2+(20J+12)N+6$，见 `R0087` 的 `Mont.action_eq` |
| 本轮证明实际比较的数值 | 只取更小的 $16JN^2$。当 $p>2^J$ 时 $c>J$，所以 $16cJN^2\ge16b^2$ |
| 同一输入上的其余费用 | 尚须取得并认证因子表，装载实际底数，处理结点合并、乘积、余数、可能的 gcd、清栈及尾部检查。下界中全部舍去 |

`batch_limit` 与 `bookend_limit` 在各自可达输入上对任意固定 $J,C$ 给出 $V(b)+C<16cJN^2$。这是对计数和扫描预算的无条件结论。把它用于一台具体核验机，还须证明该机确实到达相关调用并逐次支付这个下界。若先用其他算法提前拒绝、按值缩位或不再形成完整表，这个推论需要重做。

给 E0a 的建议是保留首尾编码的单射与素数成功率接口，独立研究绕开全宽动作链的条件。先在 $B=3$ 的路径测试改动能否在消去幂以前生效。一个仅排除所有偶数高次幂或仅合并相同素因子的优化无法消掉本轮下界。新的独立单模数判据不在这里的假设内。

## 复现与续算

云端独立盘目录 `${WORKDIR}`，Lean 4.36.0，沿用前一轮锁定的 Mathlib 和 `offline.toml`。源码为 `R0169` 的 16 个新增文件，云端 `e3-final4.tar` 已逐文件对照编译输入，SHA-256 为 `原校验值已省略`。

- 主模块仅依赖本分支。单独运行 [gap.sh](../tools/e3/gap.sh) 可只核验主模块。
- `overlay4` 复用[前轮只读视图](E3-short.md)的 `R0103` 与 `R0097`，加本轮主模块的链接。
- `overlay206` 隔离新版，移除该视图中旧的 `SharedTest`、`SharedBudget`、`Balanced` 链接，替换 `EF/ReadCost` 和 `Speed` 的编译链接。新增输入只取自本地提交 `R0087`。归档 `e3-speed.tar` 含 `BitRace/EF/ReadCost`、`BitRace/EF/VerifierSplit`、`BitRace/Speed`。归档 `e3-206.tar` 在 `BitRace/EF/Criterion` 下依次编译 `SharedTest`、`SharedBudget`、`Lift`、`Cluster`、`Affine`、`Moments`、`Density`、`Seeds`、`Sampler`、`Coins`、`Retry`、`Parameters`、`OddCredit`、`Wide`、`Tolerance`、`Universal`、`Executable`、`DivisorBound`、`DivisorWord`、`Slim`、`SmallTax`、`Tuples`、`ShortProducts`、`PairRate`。保留主构建目录供 `Conjectures` 使用。没有合并两版同名声明。
- `logs/phase4/release.log` 和 `logs/phase4/gap.YvD9cdt5` 记录 217 项构建、10 个主模块和 8 个交叉模块的严格编译与内核重放、93 项公理检查。只允许 `propext`、`Classical.choice`、`Quot.sound`。退出码 0。70 条的检查点 `checkpoints/phase4/final` 的 SHA-256 为 `原校验值已省略`。前轮检查点已复核。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_NUM_THREADS=4
sha256sum --quiet -c checkpoints/phase4/final
sha256sum --quiet -c logs/phase4/gap.YvD9cdt5/SHA256SUMS
E3_BATCH="$PWD/overlay206" E3_OVERLAY="$PWD/overlay4" E3_LAKE_FILE=offline.toml E3_LOG_DIR=logs/phase4 bash tools/e3/gap.sh
python3 -IB tools/e3/gap.py
```

[gap.py](../tools/e3/gap.py) 穷举 3 至 14 位字和全部前缀长度。对 4097 至 8191 的全部奇数，464 个素数的 14,848 个字中有 14,822 个满足大阶条件，1,584 个合数的 50,688 个字中有 321 个通过主幂。两列测试不同，均未测整机接受。另测 9 个结构化输入，轮筛取不超过 97 的素数乘积。首尾编码的 203、913、1116 位例子分别得到自动因子 16、8、8 和实际阶 17、73、89。部分小例的辅助素数未达到无穷族定理采用的充分门槛，脚本逐例直接核对整除、模幂及阶。完整输出只在云端 `logs/phase4/regression`。
