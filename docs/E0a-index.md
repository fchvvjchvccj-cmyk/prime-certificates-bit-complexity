# E0a · 轨道指数上界、三模数共享与完整卷积的限制

2026-12-13，任务 `L-prime-certificates-faster-uniform-bit-race`，本地分支 `研究版`，起点 `R0055`。算术接口采用统一制证第十六轮 `R0052` 的 Good、Packet、Call。**单靠低指数包无法完成该轮的纯局部终检。** 三个半阶包已能共享参数，本轮同时确定了这类改进的计分上限。

## 一项必需的高指数证据

设 $b=n.\mathrm{size}$，共同参数 $d>0$。第十六轮要求包按不同素数 $h$ 严格递增，$n$ 与 $h$ 互素，素因子轨道成立，$o_h=\operatorname{ord}_h(n)\mid2d$。双计包还需 $o_h\mid d$。令 $S$ 为含次高位奖励的总分。子群指数为 $(h-1)/o_h$。

[流量上界](../tools/e0a/IndexCredit.lean) 只用有效性，允许因输入而变的任意多个包。若所有指数都不超过 $J$，则普通包的模数至多 $2Jd+1$，双计包至多 $Jd+1$。更一般地，若全部模数至多 $A$，双计模数至多 $B$，则对正的 $A,B$ 有

$$
2^S \le \prod_{a\in L} a.\mathrm{unit}
\le A\#\, B\# < 4^{A+B},
$$

其中 $A\#$ 是不超过 $A$ 的素数乘积。每个模数在第一份素数乘积里至多用一次，双计才用到第二份。推出 $S\le6Jd+3$。这不要求先指定模数库或制证算法。在 $bd\le S$ 时，取 $J=\lfloor(b-4)/6\rfloor$，至少有一项的指数严格大于 $J$。

[单次费用](../tools/e0a/IndexBill.lean) 对实际 Call.Full 给出 $48bh\le\mathrm{bill}$。若单次费用不超过 $\lfloor16b^2/25\rfloor$，必有 $h\le\lfloor b/75\rfloor$。当 $b\ge16$，missing 证明上段必需的那一项满足 $h\ge J+2$，任何符合 Full 的一整次调用都无法在这份预算内完成。这里没有把调用次数相加，也无须假设各段时间互不重叠。

[次数条件](../tools/e0a/IndexDegree.lean) 取 [Degree.Collection 的算术前提](../BitRace/Replay/DegreeCollection.lean)。设各次分解的次数为 $k_i$，满足

$$
\gcd(h-1,\gcd_i k_i)\mid o_h.
$$

若正整数 $r$ 能使所有 $r k_i/(h-1)$ 为整数，则 $h-1\mid r o_h$。这是把公因子提到有限集 gcd 外所得。它约束这些次数比例的**公共分母**。不推出某一个次数本身很大，也不限制分解的次数差。

| $b=131072$ 时 | 界 |
|---|---:|
| 活跃路径预算 | 10995116277 |
| 完整调用可负担的槽数上界 | 1747 |
| 纯局部终检某项必需的指数和公共分母下界 | 21845 |
| 同一项的模数下界 | 21846 |
| 该项一次 Full 调用费用下界 | 137443147776 |

在 $d=9$ 下，若每项要么指数至多 2，要么能负担一次 Full，令 $A=\max(37,1747), B=\max(19,1747)$，则 $S<6988$。达标需 1179648 分，其他来源至少补 1172661 分才有可能。此界只约束上述两种来源。若有单独的主素数幂或其他计分项，应把其贡献加回，见 remainder。第十七、十八轮的双侧对齐、专用局部核验、无需完整卷积的共享算法也需另行分析。没有得到母题的普遍不可能性结论。

## 满阶和半阶在 d=9 的精确极限

[IndexNine](../tools/e0a/IndexNine.lean) 由 $o_h\mid18$、$o_h\mid h-1$、$h-1\le2o_h$ 把穷举缩至 $h<38$ 和 $1\le o_h\le18$。表内按单计或双计取允许的最高分，再利用严格升序排除重复。

| 素模数 | 2 | 3 | 5 | 7 | 13 | 19 | 37 | 总分 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 任意输入的上界 | 2 | 3 | 2 | 5 | 3 | 8 | 5 | 28 |
| 下述八次式输入的上界 | 2 | 1 | 0 | 5 | 0 | 8 | 5 | 21 |

[IndexSharp](../tools/e0a/IndexSharp.lean) 用素数 4729 验证第一行可同时达到。第二行用 $n\bmod(3,5,13)=(2,2,12)$ 排除三项奖励或模数。模 5 的阶不整除 18，模 13 的阶只有 2，模 3 不能双计。两行均限定指数至多二。

## 从两个根增加到三个根

延续[共享四次见证](E0a-twin.md)，取 $P(y)=9y^4+13y^2+1$。代入 $y=x+r$，令 $r^2=37$。在二次代数中有

$$P(x+r)=A+Br,\quad A=9x^4+2011x^2+12803,\quad B=2x(18x^2+679).$$

[NormThird](../BitRace/Replay/NormThird.lean) 在 $A^2=37B^2\pmod n$ 且 $12,B$ 为单位时取 $r=-A/B$。于是 $r^2=37$ 且 $P(x+r)=0$，再由 joint_iff 得到 $-7,-19$ 的平方根。三份证据共享 $x$，每个模数的互素和阶仍需分别成立。

令 $j=16+18t$、$x=2^j$、$n=A^2-37B^2$。对所有自然数 $t$ 都成立以下结论。

- [NormThirdUnit](../BitRace/Replay/NormThirdUnit.lean) 使用 $36A+1808989=(18x^2+679)(18x^2+3343)$，将单位检查缩为 $18x^2+679$ 与 1808989 互素。证明 $4^{18\cdot136}\equiv1$ 后逐个核验 136 个余类。无需对每个大输入跑 gcd。
- [NormThirdFamily](../BitRace/Replay/NormThirdFamily.lean) 给出 $b=8j+7=135+144t$，参数 $x$ 占 $j+1$ 位。$n$ 模 7、19、37 分别为 2、17、3，阶分别为 3、9、18。共同参数仍为 9。此处参数位数只描述表示方式，不保证一般输入都能找到短根。
- [ThirdCredit](../tools/e0a/ThirdCredit.lean) 在 Good 的实定义下，7 和 19 双计、37 单计，三项合计 18 分。再补模 2 和 3 达到 21 分。optimal 证明同一输入上该类包无法再提高分数。
- 对 $t=5k+1$，11 整除 $n$，有无界合数命中族。条件成立只交付五个局部包，不能直接接受。没有证明这组输入中有无穷多素数。

## E0b、E0c 和 F 的交接进度

[NormThirdLayout](../BitRace/Replay/NormThirdLayout.lean) 证明 n.bits 精确等于下面的位串。每个十进制头按低位在前补到 32 位，后跟 $36t$ 个填充位。最后再接 80 的七位小端串。

| 头 | 163916809 | 4278226894 | 656862 | 4294955542 |
|---|---:|---:|---:|---:|
| 填充值 | 0 | 1 | 0 | 1 |

[逐指令模拟](../tools/e0a/third_cases.py) 把第二、四段的首零移入前一头，使每个间隙遇到的下一头首位与填充位相反。每读一位就写 A，每满 36 个填充位增加对应计数。B 交错存放四个二进制计数，遇到进位只展开被影响的低列，借用 A 顶部暂存并复原。格式错误继续保存输入并清 B。出口 A 为原输入反序，B 空，未引入随机位或证书位。

[NormThirdCounter](../BitRace/Replay/NormThirdCounter.lean) 证明计数、所有列逐位相同与计数相同的等价、以及进位摊还界。令 $C$ 为增量次数，$V$ 为访问列数，$H$ 为最终列高。每次增量的访问列数加上置一位数的净增长恰为 2，故 $V\le2C,H\le C$。按模拟器的指令分解，读写及结束 $2b+2$，每次临时封底两步，旧列 18 步，每个新列少三次读，末尾每列清四步，故模型时钟

$$T=2b+2+2C+18V+H,\qquad 12T\le37b+24\quad(36C\le b).$$

[ThirdBridge](../tools/e0a/ThirdBridge.lean) 的 counted 假设分段结果与实际位串一致，从列检查推到 Good 和精确上限。**完整分段状态机、计数器与列操作逐步对应的 Runs 定理还未证明。** 此处不把模型费用当成已编译双栈时钟。未命中不能据此拒绝，命中还要继续终检，后继费用另计。模拟 12 个正例，2307 个变异或间隙不等样例以及 6 个截断例。131175 位正例使用 400250 步，131319 位正例使用 400618 步，后一例被 11 整除。

## E3 新边界样例

[FactorBoundary](../tools/e0a/FactorBoundary.lean) 用第十六轮定义复算 E3 的 `R0056` 样例。$147709=6\cdot24618+1$，对 $n=2^{147709}-1$ 在内核独立验证素因子 5908361。由 [TowerSix](../BitRace/Replay/TowerSix.lean) 和 [FactorCredit](../tools/e0a/FactorCredit.lean)，任一 $F=q^k\mid n-1$ 的 seed 至多 98472 分，其他有效包总分小于 $68d$。故对每个 $d>0$ 至少差 $49169d+1$ 分。在 $d=1$ 时有效包至多 44 分，缺口至少 49193 分。未从分数缺口推出统一拒绝程序，也未将离线因子视作免费输入。

E3 后续的 `R0050` 已经筛掉上例，新边界为 150827 位。对此增加[一般奇因子界](../BitRace/Replay/NormOddBound.lean)。设 $b=2rt+1$、$r\ge5$ 为奇数、$t\ge2$，$X=2^t$，$n=2^b-1$。对任意素数 $q$ 和 $q^k\mid n-1$，有

$$q^k<2X^{r-1},\qquad \mathrm{points}(\mathrm{seed}(q^k))\le 2t(r-1)+1.$$

证明把 $n-1=2(X^{2r}-1)$ 分成三种情形。二进部分只有一个 2。若奇素数 $q\mid X^2-1$，用提升指数公式得 $q^k\le r(X^2-1)\le X^{r-1}$。否则 $q^k$ 只能整除 $X^r-1$ 或 $X^r+1$ 中的一个，且与同侧的 $X-1$ 或 $X+1$ 互素。由 $r$ 为奇数可约去同侧因子。这里允许 $r$ 为合数。

[FactorOdd](../tools/e0a/FactorOdd.lean) 取 $r=13,t=5801$，核验 25640591 为 $2^{150827}-1$ 的素因子。不使用其最小性。主素数幂至多 139225 分，其他有效包严格少于 $74d$ 分，总缺口超过 $11528d$。在 $d=1$ 时，其他包至多 49 分，缺口至少 11553 分。

## 复验与下一步

云端独立盘 `${WORKDIR}`。Lean 4.36.0、锁定 Mathlib。起点依赖的摘要和 race-credit-1213/verify 的 strict.sha256 已核验。用 [TowerCredit 的完整环境](E0a-tower.md) 设置 LEAN_PATH、opts、PATH、临时目录，联合文件放在运行目录顶层。上轮成果 TwinCredit、FactorCredit 和 TowerCredit 使用原有 olean，分组导入以免混合旧依赖。可用 `git log -1 -- BitRace/Replay/NormThird.lean` 定位本地提交。

```bash
set -e
sha256sum --quiet -c checkpoints/{NormThird*,NormOddBound,Index*,ThirdCredit,ThirdBridge,FactorBoundary,FactorOdd,index*,third*,odd-bound,odd-factor}.sha256
for m in NormThird NormThirdUnit NormThirdFamily NormThirdLayout NormThirdCounter NormOddBound
do
  f=BitRace/Replay/$m
  lean "${opts[@]}" -o "$f.olean" "$f.lean"
  leanchecker -v BitRace.Replay.$m
done
for m in IndexCredit IndexBill IndexDegree IndexNine IndexSharp ThirdCredit ThirdBridge FactorBoundary FactorOdd
do
  lean "${opts[@]}" -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
python3 -B third_cases.py
```

6 个本分支模块和 9 个联合模块严格编译、内核重放通过。90 项公理检查仅见 propext、Classical.choice、Quot.sound。日志见 logs/{third,third-count,third-bridge,index-core,index-tight,index-degree,odd-bound,odd-factor}-axioms、logs/replay-*、logs/third-cases。未全仓重编。

优先研究可绕开完整卷积的高指数证据，或能给出大部分所需分数的额外主因子。继续增加低指数平方根无法单独解决第十六轮纯局部终检。
