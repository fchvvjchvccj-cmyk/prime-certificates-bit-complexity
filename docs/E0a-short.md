# E0a　只抽一个短字的显式保证

[总览](E0a.md) · [判据](E0a-universal.md) · [共享求阶](E0a-shared.md) · [真实装载器的接口](../BitRace/ShortRace.lean)

## 结论

对每个 $b\ge2048$ 位素数 $p$，取 $w=1+\lfloor3b/8\rfloor$。均匀选择 $w$ 位低位在先的字 $z$，令 $x$ 为 $1+\operatorname{val}(z)$ 或 $2^w+\operatorname{val}(z)$。还可用任意单射取 $0<x<2^{w+1}$。固定任意单位 $c\in\mathbb F_p^\times$，把 $xc\bmod p$ 送给 `LargeOrder.test`。失败概率至多 $1/(8b)$。即使所有失败字都走到最后，这个保证也足以在下述全叶时限条件下支付重试。

例如 $b=2048$ 时抽 769 位，失败比例至多 $1/16384$。若机器中选 $c=R^{-1}$，短字 $x$ 可以直接作为底数的蒙哥马利代表。仍要装入、补齐、重排、在冗余表示中正确判断是否为 1，并在需要时转回标准剩余。缩放依赖输入但必须对同一素数的所有字保持一致。可靠性应对合数另证，选择 $R$ 为二幂时先处理偶数。

## 从阶的约数到短整数乘积

1. [DivisorWord](../BitRace/EF/Criterion/DivisorWord.lean) 的 `miss_sum` 对 $a=1+i$ 证明失败字至多
   $$
   \sum_{d\mid p-1,\ d^3\le p}d\ \le\ \tau(p-1)2^{\lceil b/3\rceil}.
   $$
   原因是每个坏字的阶 $d$ 满足上式限制且 $X^d-1$ 在域内至多有 $d$ 个根。对任意域内单射也成立。`projected_count` 允许 $p-1=mu$，投影后使用 $d\mid m$ 和每项 $ud$ 个根。计数无需机器求 $\tau$。
2. [DivisorBound](../BitRace/EF/Criterion/DivisorBound.lean) 对任意 $D>0$ 用 $(e+1)^D\le q^e$（$q\ge 2^D$）和 $(e+1)^D\le D^D q^e$（其余素数）逐因子相乘。第二式写 $e=Dj+r$ 后用 $j+1\le2^j$。`Slim.failure_rate` 取 $D=32$，由 $3/8-1/3-1/32=1/96$ 得 $b\ge 2^{42}$ 足够。这个大起点的优点是编码完全不受短整数值域的限制。
3. [SmallTax](../BitRace/EF/Criterion/SmallTax.lean) 改为 $D=8$，按 $q$ 在 $[2,16),[16,32),[32,64),[64,256),[256,\infty)$ 五段把 $(e+1)^8/q^e$ 分别界为 $2^{24},2^8,2^3,2^2,1$。当 $q\ge32$，从 $e=1$ 起只需用 $(e+2)/(e+1)\le3/2$。内核归约验证小素数的总指数为 277。因此 $0<j<2^v$ 时 $\tau(j)\le2^{D(v)}$，其中 $D(v)=\lceil(277+v)/8\rceil$。
4. [Tuples](../BitRace/EF/Criterion/Tuples.lean) 和 [ShortProducts](../BitRace/EF/Criterion/ShortProducts.lean) 的 `family_bound` 以 $A\subseteq[1,H)$ 表示失败整数。每个 $x$ 满足 $(xc)^{ud}=1$，其中 $d\mid m$ 且 $d^3\le p$。取覆盖最多整数的一个 $d$，至少覆盖 $|A|/\tau(m)$ 个。若 $H^L\le p$ 且所有 $0<j<H^L$ 的 $\tau(j)\le C$，则
   $$
   |A|^L\le \tau(m)^L\,C^{L-1}u\,2^{\lceil b/3\rceil}.
   $$
   同一组内 $L$ 个数的有序积 $j$ 均满足 $(jc^L)^{ud}=1$，且未超过模数，因此整数积至多 $ud$ 种。给定一个积，前 $L-1$ 个数都是其约数，其余一项唯一。
5. [PairRate](../BitRace/EF/Criterion/PairRate.lean) 取 $L=2,H=2^{w+1},u=1,m=p-1$。`pair_room` 对所有 $b\ge2048$ 证明 $2(w+1)<b$ 以及
   $$
   2D(b)+D(2(w+1))+\lceil b/3\rceil+2(\operatorname{size}(b)+3)\le2w .
   $$
   两式与第 4 步合并就有 $8b|A|\le2^w$。`rate_words` 对应普通低位字。整个推导只在证明中使用整数数对，实际运行只抽一个字。

## 给重放器与计时方

沿用协作提交 `R0102` 的输入扫描器和其依赖，含 `R0103` 的固定常数归约。`WordScan.Backend` 入口处整数已读完，栈 A 顶到尾为 `n.bits.reverse`，栈 B 为 `true :: z.reverse`。编码 `OrderSample.base` 正好是带高位标记的数，`ordinary` 需要去标记再加一。后端确定性运行到停机前的全部指令记 $W(n,z)$。对每个完整字，
$$
 t=2b+2w+W+3,\qquad g=2b+3w+W+3,\qquad v=2b+2w+W+4.
$$
追加一位得到预算内同耗时拒绝。成功、最贵失败、合数全路径均需计入各自实际 $W$。不能再加一次 `OddPlan` 的首位开销。`Backend.scaled_rate` 允许后端接受所有通过的字，可靠性须另给。`Backend.narrow_frozen` 针对未缩放版本，要求固定有限状态后端满足逐字规格、小输入正确及下述上界。

- 素数和合数分别存在与位数无关的常数 $a,c$，使各自所有完整字的 $v\le V+a$ 和 $v\le V+c$。
- 统一起点 $m\ge\max(2048,1024+2a)$。与原不等式之间的固定常数由已经证明的栈节省和重放归约处理，不允许取 $a$ 或 $c$ 随位数增长。

条件具备后，成功选择的存在性、长度、总失败质量和 F 均不需要另作假设。对独立的 `OddPlan` 也保留了 `Slim.frozen` 和 `pays_of_count`。当前欠缺满足时限的后端。取全分解、认证、共享幂、比较、清理均须收费。[已编译的逐次全宽模幂](E0a-chain.md) 不能给出该后端。

## 复验

本阶段从 `R0097` 起步。在云端独立盘 `${WORKDIR}` 运行 `lake build`、带 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` 的 `lake env lean BitRace/ShortRace.lean`，以及 `bash tools/bit-race-d3/check.sh --replay`。工具链 Lean 4.36.0 和 Mathlib 锁定版本不变。构建 359 项，审计 177 模块、5,029 个声明和 8 个独立定理，依赖仅含 `Classical.choice`、`Quot.sound`、`propext`。含 `Audit` 共 178 项内核重放全部通过。日志 `../logs/{build,strict,replay}-slim.log`，检查点 `../checkpoints/slim{,-audit}.sha256` 两份均复核通过。输入归档 `../inputs/e0a-slim.tar` 的 SHA-256 为 `原校验值已省略`。
