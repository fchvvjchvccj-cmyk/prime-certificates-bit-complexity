# 共享加法链的首个商与动态间距筛

[研究总览](E3.md) · [按需扫描](E3-prefix.md) · [提前判零](E3-zero.md)

**结论**　共享 Lucas 链能合并多个目标，但有些合数的首个商已经过长。对这些输入逐次写满余数的实现会超时。新九轨筛能在大奇数的实际计时内拒绝整个偶间距族。奇间距仍有漏筛族，全零短字上有保持输出不变的独立捷径。尚缺统一的取因子、认证、模运算和后端搬运时限。

## 同一条链上的下界

采用 [Thirty.lean](../tools/e3/Thirty.lean) 的记号，省略命名空间 BitRace.Replay.Composite。置

$$
n=R(2^k,p)=\sum_{j=0}^{p-1}2^{kj},\qquad b=k(p-1)+1,\qquad b-1=30d,\quad d\ge3.
$$

令 $x=2^d$。若奇素数 $q\mid n-1$，则 $q\mid R(2^k,p-1)$，所以 $q\mid x^{30}-1$。Thirty.split_bound 核对下式并逐块证明每块在 $(0,2x^8)$ 中。

$$
\begin{aligned}
x^{30}-1={}&(x^6-1)(x^8+x^6+x^4+x^2+1)\\
&\cdot(x^8-x^7+x^5-x^4+x^3-x+1)\\
&\cdot(x^8+x^7-x^5-x^4-x^3+x+1).
\end{aligned}
$$

于是所有素因子（含 2）都有 $q<2^{8d+1}$。若从指数 1 出发，每一项为两项已有指数之和，任意下标 i 的指数至多 $2^i$。只要求链在下标 i 出现 $(n-1)/q$。由 $2^{30d}\le n-1<2^{8d+1+i}$，整数性给出

$$
i\ge22d,\qquad 15i\ge11(b-1).
$$

这比最初估计多保留一步。证明只用 [Chain.exponent_le](../BitRace/Replay/Barriers.lean)，链允许乱序目标和复用中间幂，无需构造主指数 n−1。**Thirty.index_general** 包含 $k=120t$ 的原猜想，也包含任意 k 且 $p\equiv1\pmod{30}$ 的变体。

### 对实际时间的含义

- **Thirty.cost** 在 $b\ge300$、$C\le b$ 时证明，若实际工作量 $W\ge b(i-\lfloor b/30\rfloor)$，则 $V(b)+C<W$。允许这么多次写回完全免费。依据为 $3U(b)\le2b^2+24b$ 与 $V\le U$。
- [LucasPath.lean](../tools/e3/LucasPath.lean) 中 **covered** 证明在偶间距族 $k=120t$ 上每个合法字、每份额外满足 Covers 的请求表都发起上述首项。**Writes** 只约束某个字的实付工作量，**slow** 和 **barrier** 用 Backend.probe 给出同字加一位 false 的预算内超时证书。Covers 在合数上没有强制要求。
- [OddLucas.lean](../tools/e3/OddLucas.lean) 中 **exposed** 的原字就是全零字，无须附加拒绝位。每个固定奇数 $k\ge15$、每个非零轮模数 m、每个起点都有更大的奇合数同时通过 wheel、Sparse、Alternating、自动二幂判别式和本次偶间距筛。该字主幂为 1，阶的立方不超过 n，可靠表不调最终 gcd，Zero.check 拒绝。若后端在该字还满足 Writes，就超时。可靠认证和 Implements 还能推出同一字的实际拒绝。额外字筛可以让 Writes 假设不成立。
- **构造**　取 $X=2^k$，m 的奇部为 l。由等差数列素数取 $p>2^k$ 且 $p\equiv1\pmod{30\varphi((X-1)kl)}$。因而 $kl\mid n-1$ 且 $30\mid p-1$，再由费马小定理得 $p\mid n-1$。令 $y=2^p$，则 $(X-1)n=(y-1)R(y,k)$，右侧两个因子均小于 n 且为正，故 n 合成。该构造不要求 k 有特定小素因子。
- [WordGate.lean](../tools/e3/WordGate.lean) 中 **quotient_index** 覆盖二幂段正向平方。若 $n=2^ku+1$ 是任意大于 1 的奇数，产生精确指数 u 的下标满足 $i+k\ge b-1$。**quotient_slow** 在 $8k\le b$、$b\ge300$、$C\le b$ 时，允许 $\lfloor b/6\rfloor$ 次写回免费，若余下每次确实花 b 步仍超时。该结论不要求 u 素，也不需要上述三十次分解。

这些时间障碍都要求实际按指定链产生精确整数指数并真正付费。移位等价、利用已知周期化简指数、跨步融合或不显式落栈需要独立核算。此处没有为全部算法或全部证书证明时间下界。

## 直接拦截偶间距族

[GapCheck](../BitRace/Replay/Composite/GapCheck.lean) · [GapPass](../BitRace/Replay/Composite/GapPass.lean) · [GapPlan](../BitRace/Replay/Composite/GapPlan.lean)

复用旧二幂机漏筛后的九轨帧 $(n,F,u)$，其中 $F=2^{v_2(n-1)}$，$n=Fu+1$，u 为奇数。三个四状态自动机并行判断以下条件。

1. 原数与商的低位完全相同，原数仅在最高的偶数位 j 多一个 1，即 $n=u+2^j,\ u<2^j$。
2. F 只有一个 1，位于偶数位 k。
3. 商不满足第二项的模式。因 u 为正奇数，这等价于排除 u=1。

于是 $(F-1)n+1=F(n-u)=2^{k+j}$ 为平方且 $n>F+1$。复用固定平方检验的可靠性引理，直接拒绝。实际控制只读位，不计算平方根。**GapCheck.automatic** 证明对任意 $s\ge1,p\ge3$ 的 $R(2^{2s},p)$，真实装载自动取得正确 F，三个条件均成立。无须给定间距、p 或素性证书。

**E0c 计时**　$H=2K\lceil b/(2K)\rceil$。旧装载和固定筛为 $b+27H+1$，旧 Pre 费用为 $\mathrm{passes}(36H+2)$。仅在前两者漏过时新增一次九轨往返 $36H+2$，其中每列九位各读写两次，另两次读空。命中 v 为三项之和加 3。未命中为三项之和加 2 再加后继树时间，原包保持不变，整数带和 B 栈空，未读取选择位。**GapCheck.rescued** 对任意满足 Tail 接口的后继，$K\ge13764,b\ge2K$ 时证明上述偶间距输入对所有证书返回拒绝且 $v<V(b)$。**prime_credit** 同步扣除新增往返。代码接在 Dyadic.plan 上，尚未与只装载 n 和抽样字的 WordScan 后端合并。

## 奇间距的全零字捷径

令 $w=1+\lfloor3b/8\rfloor$。若 $b\ge16$ 且 $n=u+2^{b-1}$，则 $2^{k+b-1}\equiv1\pmod n$。全零字给出 $a=2^w$，故其阶至多 $k+b-1<2b$，阶平方不超过 n。若 n 为素数，低阶使保留积不可能过线。若 n 为合数，原判据本来就拒绝。**WordGate.check_eq** 因此允许在该字直接拒绝，对每张表保持原来的布尔值。**matches_rep** 覆盖上述奇偶两族。这个分支只给算术等价，尚未证明与抽样栈联合的指令成本。65537 是满足最高位等式的素数，禁止用它直接拒绝所有字。

## 对照实验

[gap_lucas.py](../tools/e3/gap_lucas.py) 在云端枚举 3 至 131071 的 65535 个奇数，比较位状态和整数条件。间距筛命中 12 个，均为合数，最高位与长度条件命中 9 个。下表取 p=2161，均通过不超过 97 的素数试除。利用已知二幂周期核对全零字主幂。表中两个下标是若产生相应指数才适用的下界，不能相加，也未运行整条全宽链。

| 间距 | 位数 | 偶间距筛 | 首素因子商下标下界 | 奇商下标下界 |
| --- | ---: | --- | ---: | ---: |
| 15 | 32401 | 漏过 | 23760 | 32385 |
| 16 | 34561 | 命中 | 25344 | 34544 |
| 17 | 36721 | 漏过 | 26928 | 36703 |
| 120 | 259201 | 命中 | 190080 | 259080 |

下一步要在真实取因子程序上核对非零字是否经过收费链，并降低余数写回开销。单模数法按整行写回的障碍仍在，此处没有把其小模选取与 Lucas 主模数的费用合并。

## 云端复验与续算

本地工作树 研究版 的核验提交为 R0185，基线 R0186。沿用 [上轮独立环境](E3-prefix.md) 的 R0088，向 view5 的 BitRace/Replay/Composite 增补或更新 Prefix、Monotone、GapWord、SixPath、Bookend、OddGap、OddWord、SquareTest、GapCheck、GapPass、GapPlan。三份主模块使用 E3 自身的构建，四个交叉模块与 Request、ReachPrefix、Zero 使用独立依赖库。源包 e3-final6.tar 中九个运行文件均与核验副本相同，未下载运行产物。

logs/phase6/lucas.M34yPl6U 保留 221 项主构建、10 个模块的严格编译及内核重放、28 项公理检查，允许 propext、Classical.choice、Quot.sound。详见 [lucas.sh](../tools/e3/lucas.sh)。日志 logs/phase6/examples 对应上表，15 项检查点 checkpoints/phase6/final 的 SHA-256 为 原校验值已省略。前一轮清单也已复核。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_NUM_THREADS=4
sha256sum --quiet -c checkpoints/phase6/final
sha256sum --quiet -c logs/phase6/lucas.M34yPl6U/SHA256SUMS
(cd view5 && lake -f offline.toml build BitRace.Replay.Composite.GapPlan BitRace.Replay.Barriers BitRace.PrefixOrder)
E3_LOG_DIR=logs/phase6 E3_PREFIX="$PWD/view5/.lake/build/lib/lean" E3_LAKE_FILE=offline.toml bash tools/e3/lucas.sh
python3 -IB tools/e3/gap_lucas.py
```
