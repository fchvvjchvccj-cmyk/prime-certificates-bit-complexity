# 不能只指望少数大素数幂

对 E0a 的门槛 $p<F^3$ 或 $p<F^4$，如果只收集 $p-1$ 的至多 $J$ 个不同素因子，允许每个取到任意合法重数，能否覆盖一切大素数？[Coverage.lean](../BitRace/EF/Criterion/Coverage.lean) 把问题归约为一个精确计数条件。**外部的光滑前驱数量定理没有在项目中形式化**。下述有限样本论证和带 `Supply` 前提的结论已由 Lean 检查。全素数随机字判据没有用到这个前提。

## 有限计数

令 $A$ 是一个集合，$1<p\le Y$，$p\in A$ 时 $p-1$ 的每个素因子至多为 $L$。若 $T\ge1$，而每个 $p\in A$ 又有某个素数幂 $q^r\mid p-1$ 超过 $T$，则

$$
 |A|\le L\lfloor Y/T\rfloor.
$$

取最小越界幂 $Q_q=q^{\lfloor\log_q T\rfloor+1}$，每个例外都可写作 $p=dQ_q+1$，其中 $1\le q\le L$、$1\le d\le\lfloor Y/T\rfloor$。这个计数允许重复。直接把所有指数求和会造成不必要的损失。`rare` 给出上述界，`avoid` 由 $LY<T|A|$ 得至少一个所有素数幂都不超过 $T$ 的前驱。若 $F\mid p-1$ 且 $T^J<F$，将 $F$ 的素因子幂相乘，`many` 得 $F$ 至少含 $J+1$ 个不同素因子。

## 外部输入和适用范围

1. 对单个素数幂的立方门槛，取 $x=B^{60}$，$L=B^{18}$，$T=B^{20}$，$Y=2x$。用 [Lichtman 原文定理 1.1](https://arxiv.org/pdf/2211.09641#page=1) 的 $a=1,\ \beta=0.30$，在 $(x,2x]$ 中光滑前驱素数数量为 $\gg x/(\log x)^C$，超过 $2x/B^2$。故存在任意大的素数，对其前驱中每个素数幂都有 $Q^3\le x<p$。这一条不依赖下述 2026 年预印本。
2. 对任意固定 $J\ge1$，令 $x=L^{8J}$，$T=L^2$，$Y=5x$。[Weighted dilation graphs, smooth shifted primes and totient fibers 定理 1.2 原始 TeX](https://github.com/openai/math/blob/main/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026/build/sections/00-introduction.tex) 声称固定 $0<\delta<1/4$ 时，$(2x,5x]$ 中 $P^+(p-1)\le x^\delta$ 的数量至少为 $x^{1-o(1)}$。取 $\delta=1/(8J)$，固定 $J$、令 $L$ 足够大后，样本量超过 $5x/L$。`Supply J` 只要求无界多个 $L$ 满足这个不等式。该论文的论证没有在此独立复现。
3. 用 `unbounded` 可得对每个所需位数下限，都有更大位数的素数 $p$，使所有满足 $p\le F^4$ 且 $F\mid p-1$ 的 $F$ 都含超过 $J$ 个不同素因子。因为 $T^{4J}=x<p$。原泰勒包的门槛 $F\ge R^{k+2}$、$p<R^{4k}$ 满足该条件。这里的 $J$ 必须固定，不宣称可令其随位数任意增长。

**算法影响。** 单个 $Q$ 的免 gcd、无包路径仍可作为加速分支。仅用任意固定数量的大阶因子来拼覆盖会遇到上述缺口。在 [全素数单字方案](E0a-universal.md) 中，$F$ 的素因子个数可随输入增长，所以这种计数不排除该方案。它也不限制利用 $p+1$、椭圆曲线阶或另一种证据的算法。

## 另一种缺口是已知 q 仍会迟拒绝

[Late.lean](../BitRace/EF/Criterion/Late.lean) 给出独立的无条件结论。固定任意正轮筛模数 $M$，令 $u=2M$，取任意大素数 $q\equiv1\pmod{u+1}$，满足 $q>2^b+2^u+256(u+1)$。$n=qu+1$ 为奇合数，因 $u+1\mid n$，同时 $n\equiv1\pmod M$、$n.size>b$。$k=2$ 的取整门槛依然满足，$q\ge2^{4\lceil n.size/8\rceil}$。所有 `Hit` 都漏过，底数 2 的投影 $y=2^u<n$ 非平凡，而 $y^q\not\equiv1\bmod n$，否则 `k_two` 将推出素性。

这说明在只做固定轮筛、已取到这个 $q$、按顺序执行完整幂检查的实现中，合数能走到最后的阶检查。因子 $u+1$ 依赖 $M$，其他专门短路完全可能提前查出。另有 $n.size\le q.size+u.size+1$，所以仅从门槛和分解式推不出大素因子递归时固定位数比例的下降。$q$ 的存在性在 Lean 中使用 `Nat.exists_prime_gt_modEq_one`。
