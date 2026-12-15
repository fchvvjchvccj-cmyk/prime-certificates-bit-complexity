# 每条轨道只保留一次的整数方程

[Lean 总入口](../BitRace/ResolventRace.lean) · [模运算和整数复算](../tools/resolvent_race.py) · [测试](../tools/test_resolvent_race.py)

[标量判据](ScalarRace.md)使用次数 $\varphi(h)$ 的结式。设 $d=\mathrm{ord}_h(n)$，本版证明存在**唯一的首一整系数多项式** $Q$，满足

$$
 \operatorname{Res}_X(\Phi_h(X),Y-W_t(X))=Q(Y)^d,\qquad
 \deg Q=m=\varphi(h)/d .
$$

只需算出 $Q$ 模 $n$ 的系数，找一个根 $c$，检验 $Q(c)=0\bmod n$ 且 $\gcd(n,Q'(c))=1$。局部条件成立时，所有素因子仍然落入相同的幂轨道。无需在机器上对结式开多项式方根。

## 为什么能去除重复

对本原 $h$ 次单位根 $x$，$W_t(x)$ 在整条轨道上相等。按轨道分组后，每一组都贡献同一个线性因子的 $d$ 次幂。即使不同轨道在这个求值点碰撞，该等式仍成立。首一根的唯一性使其系数固定于所有有理数域上的自同构。这些系数同时是代数整数，因此都是整数。[下降证明](../BitRace/Replay/QuotientDescend.lean)直接在 Lean 中完成。

把 $Q(Y)$ 平移到 $Q(Y+c)$。若常数项模 $n$ 为零，$d$ 次幂的第 $d$ 项就是 $Q'(c)^d\bmod n$。因此[新条件推出原条件](../BitRace/Replay/QuotientTry.lean)。对素数两者等价。含平方因子的合数上，新条件可以更严格。例如 $n=49,h=19,t=1$ 时，前版局部检查保留 14 个值，本版只保留 6 和 43。全局仍需检查真正的因子和指数相容性。

## 怎样直接计算

设 $\tau_i$ 是所有本原 $h$ 次单位根的 $i$ 次幂之和。用 $\Phi_h$ 的系数做[牛顿递推](../BitRace/Replay/QuotientNewton.lean)，可以一次计算 $0\le i<h$ 的整数表，供同一模数复用。

记 $R_j=W_t^j\bmod(X^h-1)$，$R_0=1$，$M_j=\sum_{i<h}[X^i]R_j\,\tau_i$。若 $Q(Y)=Y^m+q_1Y^{m-1}+\cdots+q_m$，则 $q_0=1$，有[整数等式](../BitRace/Replay/QuotientTable.lean)

$$
  d j q_j = -\sum_{i=1}^j q_{j-i}M_i,\qquad 1\le j\le m.
$$

在模 $n$ 上使用同一递推，必须验证每个 $dj$ 可逆。若 $n$ 为素数且 $h<n$，则 $0<dj\le\varphi(h)<n$，所以可逆性自动成立。对手提供不可逆的除数时，该路径不得接受。[系数恢复证明](../BitRace/Replay/QuotientFlow.lean)核对了逐项唯一性和模运算结果。

一次从 $R_j$ 走到 $R_{j+1}$ 需要遍历 $d$ 个小指数 $e$。每处理 $t-X^e$，对长度 $h$ 的数组执行

$$
 r'_i=t r_i-r_{(i-e)\bmod h} \pmod n .
$$

[移位公式](../BitRace/Replay/QuotientSpin.lean)和[总轮数](../BitRace/Replay/QuotientLoop.lean)已证明，整个系数构造需要 $md=\varphi(h)$ 次移位，共更新 $h\varphi(h)\le h^2$ 个槽位。这只计算循环多项式部分的槽位，未包括构造 $\Phi_h$、求迹、行间求和、求逆、找根或双栈访存。

## 缩放和重试

现在用原始标记整数 $X$ 的蒙哥马利缩放值 $t=XR^{-1}\bmod n$。对素数，缩放是单射，[坏字界仍成立](../BitRace/Replay/QuotientScaled.lean)。131072 位时仍读 343 个随机位，前筛与轨道分离的合计失败比例小于 $2^{-86}$。这一界只保证局部标量存在。总入口保持原有 E2、E3 和后端限时求解前提。

## 数值复核

为与前版对照，以下采用相同的抽样点 $t=19$。

| $n$ | $h$ | 起始次数 | 降后次数 | 模 $n$ 可用根 |
| ---: | ---: | ---: | ---: | --- |
| 317 | 7 | 6 | 2 | 25、85 |
| 1019 | 12 | 4 | 2 | 354、370 |
| 1019 | 15 | 8 | 4 | 50、318、459、602 |
| 1019 | 20 | 8 | 4 | 187、197、527、537 |

另对未改写标记字做缩放测试，$K=16384$，4 位原字取值 3。317 上对应 $t=192$，1019 上对应 $t=607$。前者用模 7、5，后者用模 12、20，均能完成合并。小样例仅测试算术接口。

```sh
python -m tools.resolvent_race
python -m unittest tools.test_resolvent_race
```

**瓶颈**　模值查找仍只做了小整数实验。降低方程次数并没有自动压低求根费用。特别是二次情形需要寻找判别式的模平方根。合并后的大周期扫描和完整双栈实现也仍然未解决。
