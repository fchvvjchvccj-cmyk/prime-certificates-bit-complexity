# 分圆多项式分到哪一步就够用

[Lean 入口](../BitRace/DegreeRace.lean) · [零测试与提前终止](../tools/degree_race.py) · [对抗回归](../tools/test_degree_race.py)

**新条件**　取素数辅助模数 $h$，要求 $\gcd(n,h)=1$。记 $d=\mathrm{ord}_h(n)$。给出模 $n$ 的首一多项式 $P,Q$，只需要

$$
 P Q=\Phi_h,\qquad \gcd(\deg P,h-1)\mid d.
$$

则每个素因子 $p\mid n$ 满足 $p\in\langle n\rangle\bmod h$。即使 $n$ 有重复素因子也成立。找到符合条件的一次分解就能退出，不要求 $P$ 不可约，也不用指定单位根、证明某个轨道标签唯一或再检查 $P(X^{n\bmod h})$。

## 证明和多次合用

对每个 $p\mid n$，把乘积送到 $\mathbb F_p$。首一性保留次数。分圆多项式的所有不可约因子都具有相同的次数 $\mathrm{ord}_h(p)$，故该数整除 $\deg P$，也整除 $\varphi(h)$。它因此整除 $d$。单位群循环时，阶整除 $d$ 的元素必在由 $n$ 生成的子群中。[证明](../BitRace/Replay/DegreeBase.lean)允许任意已证明单位群循环的辅助模数。

若已得到若干次分解，只要

$$
 \gcd\big(\varphi(h),\deg P_1,\ldots,\deg P_s\big)\mid d
$$

也可停止。[合并证明](../BitRace/Replay/DegreeCollection.lean)允许不同分解重叠，甚至重复。实际搜索只保留能让当前最大公约数严格下降的新资料。

## 零测试的用途

OpenAI 第 142 系列的[商代数零测试](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/build/sections/02-finite-fields.tex)启发了本次构造。取短探测多项式 $W$，尝试求 $\gcd(\Phi_h,W)$。`zero_test` 在素数输入上证明，若返回的次数合适，就存在一份合格分解。合数上只对单位做除法。候选交给独立的乘积和次数检查器，任何算法声称得到的 gcd 都不能直接当作证据。

程序试用一个或两个小模数轨道上的系数和，再加小整数。例如 $n=37,h=19$，探测式 $3+X+X^2+X^{17}+X^{18}$ 给出 $1+X+3X^2+X^3+X^4$。次数为 4，虽然 $d=2$，仍有 $\gcd(4,18)=2$。继续分裂这个四次因子没有必要。试探范围是实验参数，未证明对全部素数都能在给定次数内命中。

## 可以把两个次数选得接近

令 $m=\varphi(h)/d$。素数输入时，每个 $0\le k\le m$ 都能选出 $k$ 个不可约因子，得到次数 $kd$ 的首一因子。[逐因子存在性证明](../BitRace/Replay/DegreePick.lean)不需要把因子列表交给检查器。若 $k$ 与 $m$ 互素，次数条件就成立。

对 $m\ge2$，可选 $k$ 满足 $0<2k\le m\le2k+4$。当 $m=2$ 取 1，奇数时取 $\lfloor m/2\rfloor$，4 的倍数取 $m/2-1$，其余偶数取 $m/2-2$。两边次数相差至多 $4d$。这是[有保证的选择范围](../BitRace/Replay/DegreeBalance.lean)，没有给出低价寻找任意目标因子的时间界。

## 一次实际循环乘积

当 $h$ 为素数，$\Phi_h=1+X+\cdots+X^{h-1}$。先核对两边次数和小于 $h$，补零后[循环乘积不会混叠](../BitRace/Replay/DegreeProduct.lean)。每个输出槽模 $n$ 等于 1，当且仅当乘积正确。使用上版[三轨返回程序](../BitRace/Replay/DegreeMachine.lean)，对 131072 位规范系数、块宽 16384，每槽向上补齐至 17 块，单次产生完整乘积的附加时钟为

| $h$ | 乘积返回步数 |
| ---: | ---: |
| 5 | 1,470,688,032 |
| 7 | 2,854,471,576 |
| 11 | 6,985,767,240 |
| 13 | 9,733,279,360 |
| 17 | 16,592,032,176 |

这是预排三轨上的子程序费用。模 17 的示例在核对余数前就已经超过该位长的 $V$。模 13 尚须计入分解、建立双轨、归约各槽和终检。两个完整分解要分别付费。通用次数判据不允许对任意全宽数据套用前版的半宽商界。

## E3 复验

- $n=103,h=13$，$d=2$。四次和六次分解各自都不满足次数条件，但 $\gcd(4,6,12)=2$，组合通过。重复同一份四次分解没有帮助。
- $51=3\cdot17$，模 13 得到两个真实的首一六次因子，终检也会通过。此时 $\gcd(6,12)=6$ 不整除 2，必须拒绝。
- $15=3\cdot5$，模 8 时 $(X^2+5X+2)(X^2+10X+8)=X^4+1\bmod15$，次数条件成立。但模 8 的单位群不循环，3 和 5 都不在 1、7 的轨道中。不能任意放宽单位群假设。
- 早退的因子搜索和合数非单位主元不能当作充分判素条件。联合入口仍要求正确接受、素数限时和三层筛后合数限时。

```sh
python -m tools.degree_race
python -m unittest tools.test_degree_race
```
