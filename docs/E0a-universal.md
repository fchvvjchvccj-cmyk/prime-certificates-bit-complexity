# E0a　让阶随随机字变化的全素数判据

[研究总览](E0a.md) · [可执行判据与入口](../BitRace/EF/Criterion/Executable.lean) · [联合判别式](E0a-power.md) · [奇数计时口径](E0a-odd.md)

**已证明的结论**　设 $n$ 有 $b\ge512$ 位，取 $w=\lfloor3b/4\rfloor$。选择一个低位在前的 $w$ 位字 $i$，以 $a=1+i$ 为底数。存在一套完全确定、可执行的单字判据 `LargeOrder.test n a`。若它为真，则 $n$ 必为素数。对每个素数，全部 $2^w$ 个选择中，拒绝比例至多 $1/(8b)$。不需要大素因子分布假设，不需要额外猜测因子、阶或原根。这个结论同时适用于 $p-1$ 极其光滑和含很大素因子的情形。

**尚未得到的结论**　试除、二进制幂、证据合并和一般阶的取得没有满足逐位竞速上限。已给出的试除参考实现很慢。`LargeOrder.frozen` 是一个带真实控制器、正确性和拒绝时间前提的归约。它没有证明 `D3.Frozen` 本身。

## 1　接受规则

[LargeOrder.lean](../BitRace/EF/Criterion/LargeOrder.lean) 的 `Pass n a` 检查存在整数 $F,u$ 满足

$$
 n=Fu+1,\qquad n<F^3,\qquad 0<a<n,\qquad a^F\equiv 1\pmod n,
$$
$$
 \gcd\left(n,\prod_{\substack{q\mid F\\q\ {\rm prime}}}
  (a^{F/q}-1)\right)=1,\qquad \neg \operatorname{Hit}(F,u,0).
$$

对每个素因子 $d\mid n$，第一条幂同余使 $a$ 在模 $d$ 上的阶整除 $F$，互素条件又排除了所有 $F/q$。于是阶正好为 $F$，得 $F\mid d-1$。若 $n$ 合成，E3 的 `visible_of_forced` 与 `cubic` 导致判别式命中。实现里若 $n<(F+1)^2$ 可省去判别式。若 $F$ 为单个素数幂，还可改用 `PowerWitness`，省去 gcd，见[联合证明](E0a-power.md)。

**合成阶反例。** $561=3\cdot11\cdot17=80\cdot7+1$。$5^{80}\equiv1$，而 $5^{40}$ 和 $5^{16}$ 都不等于 1 模 561。此时甚至 $561<80^2$ 且所有 `Hit` 都未命中，但 $\gcd(561,5^{40}-1)>1$。`keep_gcd` 已用 Lean 证明。这排除了把每个 gcd 条件都直接改成非平凡性比较的做法。

## 2　实际取得阶

下面是 [Decision.lean](../BitRace/EF/Criterion/Decision.lean) 和 [Strip.lean](../BitRace/EF/Criterion/Strip.lean) 采用的判据。`test` 以 `Nat.primeFactorsList` 取得含重数的列表。`attempt_iff` 接受任意已证列表，所以可以替换取得算法。机器若改用递归认证，须证明每个表项为素数、乘积精确等于 $n-1$，且要计入认证成本。可以先检测费马幂再求表。

```text
如果 a 不在 1..n−1，拒绝
如果 powmod(a,n−1,n) ≠ 1，拒绝
取得含重数的已证表 l
F ← 1, R ← n−1, C ← 1
依次读取 q ∈ l
    R ← R/q
    y ← powmod(a,F·R,n)
    如果 y ≠ 1
        F ← F·q
        C ← C·(y+n−1) mod n
如果 n ≥ F³，拒绝
如果 gcd(n,C) ≠ 1，拒绝
u ← (n−1)/F
p,s ← (u−1) div F, (u−1) mod F + 1
d ← isqrt(max(0,s²−4p))
若 p>0 且 d²+4p=s² 且 d mod 2=s mod 2，拒绝
接受
```

每个后缀入口令 $e=FR$，$R$ 是未读列表的乘积。`Tracks` 的不变量如下。

- $a^e=1\bmod n$。在素数上必有 $\gcd(n,C)=1$。
- 如果末端互素检查成立，当前每个已保留的素数 $d\mid F$ 都满足 $\gcd(n,a^{e/d}-1)=1$。
- 去掉 $q$ 时，指数从 $eq$ 变成 $e$。对每个已保留因子，新的差值整除旧的差值。保留 $q$ 时总指数不变，当前 $y-1$ 就为它提供新的互素条件。模 $n$ 累积无损，减一用 $y+n-1$，避免自然数截断。`drop`、`keep`、`combined`、`strip_spec` 分别对应这些步骤。

`Binary.compute` 从首个 1 开始，按高位到低位平方，下一位为 1 时再乘底数，所有中间值约化。`LargeOrder.hit_iff` 用整数平方根和精确等式判断，避免把负数截成零当作命中。`test_iff` 证明单字的布尔结果恰好等价于 `Pass`，包括 0、1 和合数。

## 3　为什么几乎每个字都能成功

对素数 $p$，$0<a<p$。`pass_iff` 证明判据恰好等价于 $p<\operatorname{ord}_p(a)^3$。抽到的数无需为原根。设 $t=2^{\lceil b/3\rceil}-1$。若判据不通过，则阶不超过 $t$。在域中 $X^j-1$ 的根数至多 $j$，所以坏字至多 $t(t+1)/2$ 个。这里使用的是所有底数的绝对个数上界，完全不要求短区间内均匀分布，也没有把每一轮当成独立事件。

[Wide.lean](../BitRace/EF/Criterion/Wide.lean) 证明底数到单位群的单射和有限集根数界。[Universal.lean](../BitRace/EF/Criterion/Universal.lean) 允许取

$$
 2\lceil b/3\rceil+\operatorname{size}(b)+3\le w\le b-2 .
$$

因此 $2^w<p$ 且 $8b\cdot\#\text{坏字}\le2^w$。$b\ge512$ 时所选 $w=\lfloor3b/4\rfloor$ 落在该区间。`failure_rate`、`exists_word` 和 `prime_iff_word` 作用于真实 `test`，未调用解析数论的外部前提。

## 4　全树收益和重放器的入口

[OddCredit.subset_profit](../BitRace/EF/Criterion/Tolerance.lean) 只要求一组实际成功叶的长度不超过 $b$，总权重 $\alpha\ge1-1/(8b)$。其余叶可以很长，可以失败或再抽样，全部按真实成本付费。设所有叶满足 $T.time(z)+2<V$，其中 $T$ 已读过首位。制证费用为 $T.time(z)+1+\lvert z\rvert$。因 $U-V\ge2b-125$，当 $b\ge256$ 时所选成功叶的费用小于 $U-b/2$。其他叶利用 $\lvert z\rvert<T.time(z)$ 得费用小于 $2U$。于是

$$
  (1-\alpha)2U \le b/4 < \alpha b/2,\qquad
  \sum_z 2^{-\lvert z\rvert} g(z)<\alpha U\le U\Pr(\text{成功}).
$$

这里完整计入失败重试。`universal_frozen` 允许坏字自由转接，只需保证实际接受可靠、长度为正，所有规定的好字被接受。`LargeOrder.frozen` 提供更具体的接口。给一台固定状态数的 `OddPlan`，小输入分支总是正确，较大奇数的接受串恰为本判据的成功定长字，再给预算内所有拒绝证书的严格限时，即可调用已有重放、偶数和 F 的通用定理。1 必须在小输入分支拒绝。若只想证明一个实现没有希望，在任何一条完整叶后追加一位，`OddCredit.tail_cost` 给出同价拒绝，不需另找成功叶计时条件。

## 5　实现门槛

以表长 $h=\Omega(n-1)$ 表示带重数的素因子个数。全表版本有 $h+1$ 次幂调用。因每个表项至少 2，$h<b$。每次指数至多 $n-1$，二进制模乘次数至多 $2(b-1)$，另有至多 $h$ 次模累积乘法、$h$ 次后缀除法、$h$ 次指数乘法、至多 $h$ 次保留乘法。最终还要 gcd、门槛判断、精确除法、判别式、平方根、奇偶比较和停机。求表、读写、搬运及递归在这些数之外。重复的同一素数一经保留就可以整段保留，已知上次投影不是 1，此后没有必要逐次再验同一项。参考判据保留简单的逐项实现。

[ProductBudget.lean](../BitRace/EF/Criterion/ProductBudget.lean) 给出特定串行实现的硬障碍。第一道费马幂已有至少 $b-2$ 次调用。若每次都花完整单宽扫描的指令，固定块宽 $K$ 在 $16b\ge K+32$ 且 $b\ge65$ 时已经超过 $U$。从假设的高速控制器到实际低成本算法，还缺求表、求阶及检查所需的快速实现。没有任何全素数限时结论。

## 6　云端复验

独立盘 `${WORKDIR}`，输入 `inputs/e0a-univ.tar`，SHA-256 为 `原校验值已省略`。在 `work/` 运行 `lake build`、`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true BitRace/EF/Criterion.lean` 及 `bash tools/bit-race-d3/check.sh --replay`。构建 231 项，审计 113 模块、3,404 个声明、8 个独立核对定理，重放 114 项。公理依赖只见 `propext`、`Classical.choice`、`Quot.sound`。检查点为 `checkpoints/univ.sha256`、`checkpoints/univ-audit.sha256`，云端另有 `logs/{build,strict,replay}-univ.log`。计算样例和分步费用见[三类路径](E0a-paths.md)。
