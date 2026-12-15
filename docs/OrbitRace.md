# 不分解输入前驱的分圆轨道判据

[Lean 入口](../BitRace/OrbitRace.lean) · [算术搜索与检查](../tools/orbit_race.py) · [对抗回归](../tools/test_orbit_race.py)

**进展**　辅助模数 $h$ 现在只需满足 $h>1$ 且与 $n$ 互素。无需提供 $n-1$ 的素因子表或原根。对所有 65 位以上的素数，已在 Lean 中证明存在只使用多项式大小的局部模数与检查次数的方案。**合并后的循环长度、寻找合格多项式的时间和实际双栈费用仍未解决。**

背景可参考 [Lenstra 与 Pomerance 的高斯周期判素](https://ems.press/journals/jems/articles/16019)及 [FLINT 对分圆素性算法的介绍](https://fredrikj.net/fdoc/html/algorithms/number-theory/primality-proving.html)。以下检查条件、合并逻辑、存在性和运行时间义务按本仓冻结命题分别验证。

## 两次多项式整除

取 $d=\mathrm{ord}_h(n)$，用连续乘以 $n\bmod h$ 的方法取得最小正周期。给出一个模 $n$ 的首一多项式 $P$，要求

$$
 \deg P=d,\qquad P\mid\Phi_h,\qquad P\mid P(X^{n\bmod h}).
$$

第二个整除测试可以[直接置换系数](../BitRace/Replay/PeriodShift.lean)。由 $P\mid X^h-1$，只需把第 $i$ 项送到 $(n\bmod h)i\bmod h$。次数小于 $h$，各个位置不冲突。无需真的构造 $X^n$。

若 $p\mid n$ 是素数，在模 $p$ 的代数闭包中取 $P$ 的一个根 $\zeta$。首一性保留了次数。第一个整除条件使 $\zeta$ 有精确阶 $h$。第二个条件保证 $\zeta,\zeta^n,\ldots,\zeta^{n^{d-1}}$ 全是根。由周期最小性它们互异，已占满次数。Frobenius 也把 $\zeta$ 送到根 $\zeta^p$，故

$$
 p\equiv n^j\pmod h\quad\text{对某个 }0\le j<d.
$$

[根数证明](../BitRace/Replay/PeriodBase.lean)和[模素因子转移](../BitRace/Replay/PeriodField.lean)不要求 $n$ 无平方因子。若 $n$ 本身是素数，任选 $\Phi_h$ 的一个首一不可约因子就满足两项整除，次数由有限域分圆因子定理给出。若 $d=\varphi(h)$，轨道已经覆盖全部单位，仅凭互素性就可省去这个多项式。

## 合并时必须对齐指数

设两个模数为 $H,K$，周期分别为 $d_H,d_K$。单独核对得到 $p\equiv n^i\bmod H$ 与 $p\equiv n^j\bmod K$。要把它们放进同一条幂轨道，需要 $i\equiv j\bmod\gcd(d_H,d_K)$。

共同模数 $\gcd(H,K)$ 已给出一部分相容性。还可选 $u\mid H,v\mid K$，在 $\operatorname{lcm}(u,v)$ 上补做一次局部检查。它能保证 $i,j$ 在 $\gcd(d_u,d_v)$ 下相等。若这些保证的最小公倍数连同共同模数的周期可以被 $\gcd(d_H,d_K)$ 整除，[中国剩余定理](../BitRace/Replay/PeriodLink.lean)就给出共同指数。若两周期互素则无需补查。新周期是两周期的最小公倍数。

最后得到 $M$，要求 $n<M^2$。只需在 $n^i\bmod M$ 的一个完整周期中检查位于 $[2,\lfloor\sqrt n\rfloor]$ 内的数是否整除 $n$。合数的最小素因子必在其中。[组合检查器](../BitRace/Replay/PeriodGate.lean)也允许某些局部模数重叠。

## 两条存在性结果

- 直接选 $h=n+1$，素数输入只需一个二次因子。此处的分圆多项式本身可能很大。
- 令 $b=n.\mathrm{size}$，$T=2^{\max(32,\mathrm{size}(b)+4)}$。当 $b\ge65$ 时，$T\le\max(2^{32},32b)$。可取恰有 $\log_2 T$ 位的素数作为辅助模数。它们都小于 $n$，最小公倍数大于 $n$。按需补充两两相容性检查，局部模数、补充模数和检查数量分别不超过 $T,T^2,T^2$。[Lean 供给定理](../BitRace/Replay/PeriodSupport.lean)使用已有素数密度下界，保证这套选取对每个素数都存在。

第二条保证避开指数规模的单项模数。所有周期合并得到的最小公倍数仍可能很大，逐个访问全轨道的最坏时限并未因此解决。`PowerClass.frozen` 只在给出相同恢复帧、真实后端及 E2、E3 限时证明后推出母题。

## 给 E3 的具体样例

| $n$ | 模数 | 相容性 | 合并结果 |
| ---: | --- | --- | --- |
| 317 | 7 与 5 | 周期 3 与 4 互素，模 5 无需多项式 | 模 35、周期 12，接受 |
| 1019 | 12 与 20 | 公因子 4 的周期已足够 | 模 60、周期 2，接受 |
| 1019 | 15 与 4 | 对 3 与 4 补查模 12 | 模 60、周期 2，接受 |
| 899 | 15 与 4 | 缺少相容性检查 | 拒绝合并 |

**容易误收的合数**　$899=29\cdot31$。模 15 的 $P=X^2+821X+1$ 通过，模 4 覆盖全部单位。若跳过相容性检查，模 60 的幂轨道只有 1 和 59，漏掉两个因子，会误判。实际上 29 在模 15 下需要奇指数，在模 4 下需要偶指数。补查模 12 时它的余数为 5，不在 1、11 之中。

对 317 的模 7 检查可直接用 $P=X^3+234X^2+233X+316$。317 的前驱不被 5 或 7 整除。搜索脚本用轨道和减去小常数后与分圆多项式求 gcd，候选交给单独的首一整除检查。若找不到候选，只说明这次搜索未成功。没有把小样例的命中率当成固定成功率证明。

```sh
python -m tools.orbit_race
python -m unittest tools.test_orbit_race
```
