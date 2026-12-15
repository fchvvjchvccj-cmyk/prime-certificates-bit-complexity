# E0a 与 E3 共用的素数幂阶判据

[主报告](E0a.md) · [单判别式定理](../BitRace/Replay/Composite/Power.lean) · [阶见证](../BitRace/EF/Criterion/Witness.lean) · [判别式及余类结构](../BitRace/Replay/Composite/Structure.lean)

**首选分支**　设 $q$ 为已经认证的素数，$Q=q^{r+1}$，$n=Qu+1$。令
$$
\operatorname{PowerWitness}(n,q,r,y)\quad\Longleftrightarrow\quad
0<y<n,\qquad y^Q\equiv1\bmod n,\qquad y^{Q/q}\not\equiv1\bmod n .
$$
$q$ 为素数这一前提不能省。$r=0$ 时，最后一项只是 $y\ne1$。在 $n<Q^3$ 时，令 $s=(u-1)\bmod Q+1$、$p=\lfloor(u-1)/Q\rfloor$。若 $p>0$ 且有 $d\ge0$ 满足 $d^2+4p=s^2$、$d\bmod2=s\bmod2$，则命中 `Hit Q u 0`，可直接拒绝。**有阶见证且未命中就可以接受**。单独未命中还不够。整个判据不需要 gcd 或格短向量。在平方根以上，判别式也可省去。

## 证明和最小接口

1. [Witness.lean](../BitRace/EF/Criterion/Witness.lean) 只导入 Mathlib。令 $x=y^{Q/q}$，$S=1+x+\cdots+x^{q-1}$。若 $x$ 在每个素因子 $d\mid n$ 上都为 1，则 $S\equiv q\bmod d$。又 $q\nmid n$，故 $\gcd(S,n)=1$，可在 $n\mid(x-1)S$ 中消去 $S$，与 $x\not\equiv1\bmod n$ 矛盾。这里的消去只用在证明中，机器不计算 $S$ 或 gcd。`visible_root` 对重复素因子同样成立。
2. 在某个可见素因子上，$y$ 的阶整除 $Q$ 且不整除 $Q/q$，只能等于 $Q$。`BitRace.EF.Criterion.visible_order` 输出 $\exists d$ 素且 $d\mid n,\ Q\mid d-1$。若 $n$ 合成，该因子是真因子，另一因子也为 1 模 $Q$。两因子都至少 $Q+1$，所以只要 $n<(Q+1)^2$ 即足够，见 [PowerPacket.lean](../BitRace/EF/Criterion/PowerPacket.lean) 的 `no_packet`、`k_two`。$k=2$ 时 $n<R^8$ 和 $Q\ge R^4$ 自动满足平方界。
3. E3 的 [Structure.lean](../BitRace/Replay/Composite/Structure.lean) 原样取自独立提交 `R0085`。若 $n=(Qx+1)(Qy'+1)$ 且 $x,y'>0$，则 $u=Qxy'+x+y'$。当 $n<Q^3$ 时 $xy'<Q$，由 $(x-1)(y'-1)\ge0$ 得 $x+y'\le Q$，故 $s=x+y',p=xy'$，判别式必命中。反向从 $d$ 还原两整数，得到实际因子。`cubic_power` 与 `cubic_power_iff` 在 `BitRace.Replay.Composite` 命名空间。后者是在给定阶见证时的双向等价。
4. $R=2^z$，$n<R^{4k}$，$Q\ge R^{k+2}$。`scale_power` 证明 $2\le k\le6$ 可只查 `Hit 0`。若 $k\ge7$，`prefix_power` 使用 E3 的 `two_carries` 拦截 $x+y'\in[1,Q]$ 和 $x+y'\in[Q+1,2Q]$。剩下只需排除 $0<x<R^{k-6}$ 且 $Qx+1$ 真整除 $n$，保留原前 $k-6$ 段即可。对任意不满足这两个判别式的候选，仍须给出下一步的除数排除证明。

只需将 `Witness.lean`、`Structure.lean`、`Power.lean` 按原相对路径放置并导入 `BitRace.Replay.Composite.Power`，即可复用联合定理。前两份都只导入 Mathlib。无需引入完整重放器或修改模型。`Order.lean` 现从 `Witness.lean` 导入同名的 `power_one_iff`。原来的 `prime_iff_packet` 仍适用于有多个不同素因子的阶，不能对任意这样的阶直接删掉 gcd。

## 覆盖条件

- 在素数 $p=Qu+1$ 上，取任意阶恰为 $Q$ 的元即可，`prime_iff_power_packet` 已给出见证存在性。若 $y=a^u\bmod p$，是否成功由 $a^{(p-1)/q}\ne1$ 判定，坏底数的精确比例在非零全域中为 $1/q$。当 $q$ 很小而 $Q$ 很大时，不能用 $1/Q$ 替换。短字取样的现有好比例证明以 $q$ 本身足够大为前提。
- 哪怕 $Q$ 恰好满足门槛，仍要获得它、认证 $q$、计算投影、验证幂。$q=2$ 的分解特别便宜，可从 $n-1$ 尾零直接提取。一般 $q$ 不能这样取得。$Q$ 小于立方门槛时，原来的余类包仍可按额外条件使用。若所有素数幂都太小，需要另一个充分判据。
- 电路恒等式、判别式的平方根和递归认证都要收费。未提出无条件的全素数过线结论。

## 云端复验

独立盘 `${WORKDIR}`，输入 `inputs/e0a-joint.tar`，SHA-256 为 `原校验值已省略`。在 `work/` 运行 `lake build BitRace.Replay.Composite.Power BitRace.EF.Criterion.PowerPacket`，19 项通过。随后对 `Structure`、`Power`、`Witness`、`Order`、`PowerPacket` 分别用三项严格选项复核通过，记录见 `logs/joint.log`、`logs/joint-strict.log`、`checkpoints/joint.sha256`。所有源文件保存在独立工作树，未修改 E3 工作树。
