# 欧拉函数差值判据与次指数覆盖

[联合入口](../BitRace/GapRace.lean)把要求覆盖的整数集合降到了次指数规模。方阵检查只需一个行列式，不需要换行、不要求这个行列式为素数，也无需单独判平方。数学证明中没有使用 GRH。**本结论约束证据规模，尚未达到母题的双栈时限。**

## 精确结论

设 $b=n.\mathrm{size}\ge2048$，$r=b.\mathrm{size}$。取

$$
k=\left\lfloor\sqrt{\left\lfloor b/(r+5)\right\rfloor}\right\rfloor-1,\qquad
a=\left\lfloor\frac{b-1}{k}\right\rfloor,\qquad T=2^a.
$$

如果模 $n$ 单位群的一个子群 $H$ 包含全部整数 $1,\ldots,T$ 的剩余类，并且 $|H|\mid n-1$，则 $n$ 是素数。反过来，素数的完整单位群满足条件。判据不要求 $H$ 是循环群。另一条等价条件是存在 $g$，满足 $g^{n-1}=1$ 且 $1,\ldots,T$ 都是 $g$ 的幂。

| 输入位长 | 选择个数 $k$ | 上版范围上界 | 新范围上界 |
| ---: | ---: | ---: | ---: |
| 2048 | 9 | $2^{467}$ | $2^{227}$ |
| 4096 | 14 | $2^{923}$ | $2^{292}$ |
| 131072 | 74 | $2^{29143}$ | $2^{1771}$ |

[`root_bound` 与 `subexponential`](../BitRace/GapRace.lean)给出 $a^2<2b(r+5)$。对任意固定自然数 $t$，当 $b\ge\max(2048,16t^4)$ 时，$T^t<2^b$。这些界只比较所需覆盖范围。一次消元、关系表构造与实际重试的总成本仍须单独证明。

## 核心论证

记 $D=|H|$。若 $n$ 合成，则 $D$ 同时整除 $n-1$ 和 $\varphi(n)$，所以

$$
0<D\le n-1-\varphi(n).
$$

每个素因子都大于 $T$。给 $0\le x<n$ 中的每个非单位选择一个公共素因子 $p$，映到 $(p,x/p)$。这是单射，包括 $x=0$。由不同素因子数不超过 $b$ 得到[上界](../BitRace/Replay/GapTotient.lean)

$$
T(n-\varphi(n))\le nb.
$$

另一方面，取恰有 $a$ 位的素数。由已有[素数密度定理](../BitRace/EF/Criterion/Density.lean)，其数量 $P$ 满足 $2^a<6aP$。任选 $k$ 个不同素数，乘积小于 $n$，由唯一分解得到互异的 $H$ 元素。[乘积计数](../BitRace/Replay/GapMass.lean)给出

$$
\binom Pk\le D,\qquad (2^a)^k\le(12ak)^kD.
$$

[参数选择](../BitRace/Replay/GapScale.lean)保证 $ak<b\le ak+k$，$12ak\le2^{r+4}$ 及 $(r+5)(k+1)\le a$。代入即得 $nb<TD$，与合数上界矛盾。[完整证明](../BitRace/Replay/GapProof.lean)也说明为什么仅证明某个元素的阶大于平方根不够。比如模 561 的 5 的阶是 80，超过 $\sqrt{561}$ 且整除 560，但 561 为合数。

## 为什么一个行列式足够

使用四项关系 $x_i x_j=x_k x_l\bmod n$ 和参照标签 1。把每个关系写成整数行向量，删除参照列后得到方阵 $A$。检查所有标签是单位、覆盖 $1,\ldots,T$、各行关系成立，以及 $|\det A|\mid n-1$。

[格指数证明](../BitRace/Replay/GapIndex.lean)把指数向量映到对应的单位乘积。关系行生成的格包含在该映射的核中。因此像群的大小整除行格指数 $|\det A|$。前一节的群大小判据随即适用。Lean 使用 Mathlib 的 `Submodule.natAbs_det_equiv` 与子群指数整除，不需要在控制器上求伴随矩阵或离散对数。

另一入口沿用[带坐标的矩形表](SeedRace.md)，其覆盖上界换成 $T$。对每个大素数存在合法表。矩形表的既有检查仍保留平方检查，且生成方法尚未免除指数坐标。两种程序均接入已有标记缩放、恢复帧、三位分流和严格预算。尚未给出能在预算内取得任一表的真实后继。

## 验证与交接

```sh
python3 -m tools.gap_race 2048 4096 131072
python3 -m unittest tools.test_gap_race
lake build
bash tools/bit-race-d3/check.sh --replay
```

[数值脚本](../tools/gap_race.py)在大位长只计算精确的整数参数。微型方阵使用直接的素数子集计数条件 $T\binom{\pi(T)}k>nb$ 和 $T^k<n$ 作对照。此处 $T$ 是测试指定的小整数。微型例子没有把 2048 位这个充分起点强加到小输入上。

**下一步**　即使 $2^{1771}$ 个整数也无法逐项处理。应寻找能从较少标签同时推出大量互异单位的方法，或用非枚举证据控制非单位的个数。需继续验证构图代价和所有失败路径。
