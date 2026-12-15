# 从一位素数证书提取的算法

[研究版入口](../../lean/Conjectures/PrimeCertificates/UniformPairResearch.lean) · [固定双栈机版入口](../../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair.lean) · [复验脚本](../../tools/uniform_pair/verify_single.sh)

本题允许验证器重新计算素性。最有复用价值的结果是一个**不需要知道因子、也不需要计算乘法阶的确定性素性判据**。它沿用 [AKS](https://annals.math.princeton.edu/2004/160-2/p12) 的多项式同余思路，用二元指数网格选择证明所需的模数。以下以 $b$ 表示 $n$ 的二进制位数。第 1 至 3 节说明已形式化的算法和证明，第 4 节给出已形式化的优化，第 5 节列出相应定理与复验方法。第 6 节改用共享幂选模，最多只对一个模数计算多项式幂。

## 1. 可以直接实现的判定流程

设 $A=2b+2$，$R=4bA^5+6$。所有区间含端点，空区间跳过。

```text
IsPrime(n)
  若 n < 2，返回假
  对 m 从 2 到 min(R, floor(sqrt(n)))
    若 n mod m = 0，返回假
  若 floor(sqrt(n)) < R，返回真
  对 e 从 2 到 b
    若 floor(n^(1/e))^e = n，返回假
  对 r 从 1 到 R
    对 a 从 0 到 r-1
      若 PowRow(X-a, n, r, n) ≠ Row(X^n-a, r, n)，返回假
  返回真
```

这是 [screening 对应的执行流程](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Program.lean)，区间遍历方向不影响结果。整数根用精确整数运算。从高位到低位试置第 $k$ 位，若 $(u+2^k)^e\le n$ 就保留这一位，其中 $u$ 是已选高位。第 3 节的形式化机器允许直接检查整个有界区间，正确性不依赖提前退出。

**多项式如何变成整数运算。** 在模 $n$ 的系数环中令 $X^r=1$，将 $X^s-a$ 存成长度为 $r$ 的数组。先在 $s\bmod r$ 处加一，再在 0 处减 $a$，逐项模 $n$。两处可能重合，特别是 $r=1$。相乘时把第 $i,j$ 项的积加到第 $(i+j)\bmod r$ 项。按指数的二进制位从高到低做平方乘法，初值为单位行，每位平方一次，遇到一再乘底行。

例如 $n=5,r=3,a=1$ 时，底行是 $[4,1,0]$，平方得到 $[1,3,1]$，四次幂得到 $[2,2,1]$，五次幂得到 $[4,0,1]$。最后一行正是 $X^2-1$，因为 $5\bmod3=2$。这一行通过只说明该项同余成立。

## 2. 找最后一个没有碰撞的正方形

假设合数通过。取素因子 $p$，试除保证 $p>R$。排除完全幂后还有另一素因子 $q$。下面的 $p,q$ 都只用于证明，程序无需寻找它们。

1. **把未知因子变成一张网格。** 令 $E(i,j)=n^i p^j$。比较 $q$ 进赋值可以恢复 $i$，再消去 $n^i$ 就能恢复 $j$。因此不同格点给出不同整数。
2. **用最小公倍数保证存在好模数。** 在边长 $A$ 的网格中，将所有不同指数的正差相乘得到 $D$。因子数至多 $A^4$，每项至多 $2^{2bA}$。若每个 $r\le R$ 都有碰撞，则 $\operatorname{lcm}(1,\ldots,R)\mid D$。取 $M=2bA^5$，由 [large_lcm](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Grid.lean) 得 $\operatorname{lcm}(1,\ldots,2M+6)>2^M\ge D$，矛盾。
3. **让同一个模数同时提供上下界。** 固定无碰撞的 $r$，取仍无碰撞的最大边长 $k$。于是 $A\le k$，$k^2\le r$。在边长 $k+1$ 的网格中必有不同的 $u,v$ 模 $r$ 同余，且 $\max(u,v)\le 2^{2bk}$。
4. **用根数制造矛盾。** 在特征 $p$ 的代数闭包中取本原 $r$ 次单位根 $z$。对任意 $r$ 次单位根 $w$，被检验的同余给出 $(w-a)^n=w^n-a$，Frobenius 给出同样的 $p$ 次幂关系。两者复合可推广到每个 $E(i,j)$。取 $t=k^2-1$，对 $S\subseteq\{0,\ldots,t-1\}$ 令 $F_S=\prod_{a\in S}(X-a)$。如果 $F_S(z)=F_T(z)$，则两者在 $k^2$ 个不同的 $z^{E(i,j)}$ 上相等。次数小于 $k^2$，故多项式相等。各 $a<p$ 互异，故 $S=T$。然而 $z^u=z^v$ 使所有 $F_S(z)$ 都成为 $X^u-X^v$ 的根，而 $2^{k^2-1}>2^{2bk}$，超过次数。

素数方向由 Frobenius 直接得到。完整等价性见 [test_iff](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Criterion.lean)。这一技巧适用于能把某个点的等式沿两种幂映射传播到更多点的问题。

## 3. 两个可独立复用的实现接口

- **定长打包。** 取 $Q=2^b$，用 $P=\sum_{i<r}x_iQ^i$ 保存一整行。取第 $i$ 项只需 $\lfloor P/Q^i\rfloor\bmod Q$。每次模约化后 $0\le x_i<n<Q$，所以 $P<Q^r$，中间结果只占至多 $br$ 位。这个界针对规范行。直接相乘两个打包整数会产生跨位进位，需按系数卷积再打包。见 [Packed](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Packed.lean) 与 [FastRow](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/FastRow.lean)。
- **从算法得到固定机器。** [Can](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Feasible.lean) 同时携带输出长度界和程序步数界。循环用统一的单步程序，逐次保持累加器位长界。若逻辑执行至多 $t$ 步、初始分隔符数为 $K$，则 [双栈模拟](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Simulation.lean) 至多需 $K+1+t(8(K+t)+5)$ 步。$K$ 只依赖程序。这个接口可用于其他需要证明具体机器复杂度的问题。

[证书封装](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Pair.lean) 随后只需写出一个零位。验证器读到空串、首位为一或存在第二位即可拒绝，最多三步。格式正确时独立运行判定机。这个做法依赖题目允许验证与制证使用同一时间上界，不保证验证更快。

## 4. 已经 Lean 验证的优化

### 4.1 用坐标差把模数上界降到四次

把第 1 节的试除上限和模数上限同时替换为

$$R'=8bA(A-1)^2+6.$$

在假设合数通过试除的分支，任意 $r\le R'$ 都与 $n$ 和 $p$ 互素。因此两个格点碰撞时可以约去公共的 $n$ 和 $p$ 幂。交换格点使坐标差 $(d,e)$ 满足 $d>0,e\ge 0$ 或 $d\ge 0,e<0$。对每个方向只需一个整数

$$
D_{d,e}=\begin{cases}
n^d p^e-1 & e\ge0,\\
|n^d-p^{-e}| & e<0 .
\end{cases}
$$

这里 $-(A-1)\le e\le A-1$。碰撞意味着 $r\mid D_{d,e}$。网格单射保证这些整数均为正。两类方向各有 $A(A-1)$ 个，总数为 $2A(A-1)$，每项至多 $2^{2b(A-1)}$。故其乘积至多 $2^{M'}$，其中 $M'=4bA(A-1)^2$。再用相同的最小公倍数引理，取 $R'=2M'+6$ 就足够。后面的最大正方形和根数证明不变。

这把模数范围从 $O(b^6)$ 缩小到 $O(b^4)$。关键前提是试除必须覆盖新范围。不能直接对任意输入约去公共因子。

### 4.2 只做证明需要的检查

- **模数。** 对每个素数 $\ell\le R'$，只保留不超过 $R'$ 的最大素数幂 $\ell^j$。这些数的最小公倍数仍等于原区间的最小公倍数。小于 $A^2$ 的模数必然碰撞，证明中可直接算作已碰撞，程序可跳过。
- **平移量。** 在第 2 节最后一步改取 $t=2bk+1$。仍有 $2^t>2^{2bk}$ 且 $t<k^2$。程序不知道 $k$，但 $k\le\lfloor\sqrt r\rfloor$，因此每个模数只需检查 $0\le a<\min(r,2b\lfloor\sqrt r\rfloor+1)$。
- **卷积。** [形式化实现](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/FastRow.lean) 对每个输出位置枚举全部 $(i,j)$ 再筛选。固定位置 $s$ 后，给定 $i$ 就唯一确定 $j=(s-i)\bmod r$。直接取这一项可把每次卷积的索引枚举从 $O(r^3)$ 降至 $O(r^2)$。这是系数级操作数，未计多精度位运算或双栈访问成本。

## 5. 新判据的机器核验

[优化版可执行函数](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/ReducedAlgorithm.lean) 沿用试除和完全幂检查，枚举底数 $2\le \ell\le R'$，仅在 $\ell$ 为素数时才生成其最大幂。这里检查的是有多项式数值上界的小底数。程序保留提前退出路径，用直接卷积计算多项式幂。

在命名空间 `UniformPair.Reduced` 中，`isPrime_spec` 证明对每个自然数 $n$，`isPrime n = true ↔ n.Prime`。`agrees` 进一步证明与原程序 `UniformPair.screening` 逐输入相等。可以在 Lean 中这样查看结论。

```lean
import Conjectures.PrimeCertificates.UniformPairResearch.Counts
open UniformPair.Reduced
#check isPrime_spec
#check agrees
#check quartic
#check checks_le
```

| 文件 | 关键定理和用途 |
|---|---|
| [Directions](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/Directions.lean) | `collision` 消去公共因子，`divides` 和 `bound` 控制方向差乘积 |
| [PrimePowers](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/PrimePowers.lean) | `peaks_lcm` 保持最小公倍数，`choose` 证明筛选之后仍存在合适模数 |
| [ShortTest](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/ShortTest.lean) | `shifts_enough` 同时保证插值和根数要求，`test_iff` 证明缩减后的充要条件 |
| [DirectRow](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/DirectRow.lean) | `index_iff`、`mulRow_eq` 和 `rowPow_eq` 证明直接索引、卷积和幂的等价性 |
| [ReducedAlgorithm](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/ReducedAlgorithm.lean) | `scanPowers_spec` 对任意扫描界成立，`isPrime_spec` 覆盖 0、1、提前退出和完整扫描 |
| [Counts](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/Counts.lean) | `smaller` 证明每个正位长的新范围都严格更小，`checks_le` 控制检查项总数 |

### 检查量

`quartic` 得到精确展开式 $R'=64b^4+128b^3+80b^2+16b+6$。由 $R'\le64(b+1)^4$，每个被选模数最多使用 $16(b+1)^3$ 个平移量。对符合条件的素数底数求和，即使没有提前退出，待检查的同余项也至多为

$$\mathrm{checks}(b)\le1024(b+1)^7.$$

这个界计数的是同余项。每项仍要做多次卷积。没有从该界推断整机时间，也没有将新算法重新编译成两张控制表或测量实际加速比。

### 复验

[核验脚本](../../tools/uniform_pair/verify_single.sh) 将两轮实验合并到同一套 Lake 环境。研究版沿用原始机器的 [Uniform](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform) 模块。优化版单独导入，便于比较。

[缩减判据测试](../../tools/uniform_pair/CheckReduced.lean) 覆盖 0 到 500 的素性、9 个素数和 13 个合数的内部扫描、空扫描与阈值边界，以及 288 组新旧同余检查对照。全输入结论由等价定理保证。

## 6. 只为一个模数计算多项式幂

入口为 [SingleAlgorithm](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/SingleAlgorithm.lean) 的 `UniformPair.Single.isPrime`。这一版改用 AKS 的乘法阶条件筛选模数。它先做整数运算，最多只对一个模数检查多项式同余。`run_spec` 允许任意预试除上限，`agrees` 和 `agrees_original` 分别证明对每个输入都与第 5 节程序、最初的 `screening` 相等。三版源码均保留。

```lean
import Conjectures.PrimeCertificates.UniformPairResearch.SingleCounts
open UniformPair.Single
#check shared_spec
#check test_iff
#check isPrime_spec
#check checks_sq_le
```

### 6.1 先选模，再补足试除

令 $w=b^2$，$B=b^5+b^3+6$。

1. 拒绝 $n<2$。若 $\lfloor\sqrt n\rfloor$ 不超过第 4 节的 $R'$，保留试除至平方根的快路径。否则先试除到 $w$，遇到因子就拒绝。
2. 从 $w+1$ 起按升序寻找满足 $n^d\not\equiv1\pmod r$ 对所有 $1\le d\le w$ 成立的模数。若到 $B-1$ 仍无命中，则取 $B$。只补查尚未试除的部分，至 $\min(r,\lfloor\sqrt n\rfloor)$。如果已试至平方根且未找到因子，则接受。
3. 排除完全幂。只在选中的 $r$ 上检查 $1\le a<b\lfloor\sqrt r\rfloor$ 的同余。平移量零恒成立，可以跳过。

[SelectModulus](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/SelectModulus.lean) 证明了返回端点的安全性。假如区间 $1,\ldots,B$ 内每个模数都使某个幂回到一，则整个区间的最小公倍数整除正整数 $\prod_{d=1}^w(n^d-1)$。后者至多为 $2^{bw(w+1)/2}$，与 `large_lcm` 矛盾。若最小素因子大于选中的模数，则所有被跳过的 $r\le w$ 都与 $n$ 互素。它们装不下 $w+1$ 个不同的幂余数，所以合格模数一定会出现在搜索区间内。非互素候选虽然也满足不回到一的条件，但其公因子会在试除中暴露。

### 6.2 Lucas 共享幂的适用范围

这里借鉴其复用中间幂的思路。选模所需的指数是连续区间，因此 [SharedPowers](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/SharedPowers.lean) 用大小步法实现，不依赖 Lucas 模块或 $n-1$ 的分解。不同 $a$ 的底数 $X-a$ 随之改变，不能直接拿这一条链共享它们的幂值。

- 小步阶段把 $n^i\bmod r$（$0\le i<b$）存入哈希集合，保留下一个余数 $s=n^b\bmod r$。
- 大步阶段查询 $s,s^2,\ldots,s^b$ 的余数，首次命中即停止。每个 $1\le d\le b^2$ 都能唯一写为 $(j+1)b-i$，其中 $0\le i,j<b$。当 $\gcd(n,r)=1$ 时，命中等价于某个正次幂回到一。若不互素，正次幂无法回到一，直接走试除。
- 正位数下，每个候选至多做 $b+(b-1)=2b-1$ 次模乘，最多存 $b$ 个不同余数。逐次乘法完整扫描需要 $b^2$ 次模乘。模乘计数不含求最大公因数、哈希和分配内存的代价。

### 6.3 为何一个模数就够

在假设合数通过的分支，取最小素因子 $p>r$，令 $u=n/p$。排除完全幂后另有素因子 $q\ne p$ 整除 $u$。在特征 $p$ 的域中，利用 Frobenius 的单射性，从 $n$ 次幂同余消去一次 $p$ 次幂，得到 $u$ 次幂也与平移相容。这一步允许 $p\mid u$。

对角线含有 $1,n,\ldots,n^{b^2}$ 的余数，故 $b^2<t\le r$。令 $k=\lfloor\sqrt t\rfloor$，则 $bk<t$。下一层 $(k+1)^2$ 个格点必有碰撞，两个指数不同且都至多为 $u^kp^k=n^k<2^{bk}$。

[SingleCriterion](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/SingleCriterion.lean) 用 $0\le a<bk$ 的线性因子构造子集积。每个多项式次数小于 $t$，可以在上述 $t$ 个点上插值。由此得到 $2^{bk}$ 个不同的值，却都是两个碰撞指数对应幂多项式之差的根，超过次数。程序无需知道 $u,p,q,t,k$。

### 6.4 运算量与取舍

[SingleCounts](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/SingleCounts.lean) 分别计算搜索和同余检查的成本。最坏搜索端点从四次升到五次，完整候选预算下的模乘上界为 $2b^6+2b^4+12b$。按上限安排的同余项数 $C=b\lfloor\sqrt r\rfloor-1$ 满足

$$ C^2\le b^7+b^5+6b^2. $$

由此将已证明的同余项数上界从第 5 节的 $O(b^7)$ 改进到 $O(b^{7/2})$。单项的长度仍取决于 $r$，两版选择的模数可以不同。

[SparseRow](../../lean/Conjectures/PrimeCertificates/UniformPairResearch/SparseRow.lean) 将一次平方的系数乘法从 $r^2$ 次减至 $r(r+1)/2$ 次。对称项用加法翻倍，对角项只取一次，仍要判断 $r^2$ 个下标。指数的置位步骤是乘 $X-a$，每个输出只需前一项和本项，共 $r$ 次系数乘法。实现中用倒序尾递归直接计算每个平方系数，外层一次性生成向量。这样避免了逐个读系数时重复构造整行和反复分配下标列表。上述界均不代表多精度位成本或双栈机时间。固定双栈机的实现与计时范围见第 7 节。

### 6.5 研究版复验

在仓库根目录使用锁定的 Lean 4.36.0 和 Mathlib。首次执行前按 [README](../../README.md) 准备依赖。以下两个核验命令任选一个，后者会额外运行完整同余分支。

```bash
bash tools/uniform_pair/verify_single.sh
bash tools/uniform_pair/verify_single.sh --full
```

脚本构建研究版，逐个重放 13 个优化模块并核查 40 项定理的公理依赖。允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。日志分别保存在 `.lake/uniform-pair.*` 内。[单模数测试](../../tools/uniform_pair/CheckSingle.lean) 覆盖 4,704 组共享幂与直接取幂对照、0 到 500 的三种试除配置、9 个素数与 13 个合数的内部扫描和 480 组循环幂对照。

[完整分支测试](../../tools/uniform_pair/CheckFullScan.lean) 把预试除上限设为零。原研究版实测中，素数 131071 以模数 331 通过全部 305 个平移量，合数 $1022117=1009\times1013$ 在模数 409 的同余分支被拒绝。默认配置对这两个输入可直接通过试除得出结论。

[性能测试](../../tools/uniform_pair/BenchShared.lean) 的第一条命令比较逐次模乘与共享幂完整扫描，第二条测量 $n=100003,a=3$ 的单项同余。原研究环境下，512 位选模样例从 45.02 毫秒降至 1.39 毫秒。模数为 113 的单项同余在修复重复构造系数向量后从 10.35 秒降至约 75 毫秒。这些局部计时取决于环境，不能推算整机加速倍数。

```bash
lake env lean --run tools/uniform_pair/BenchShared.lean
lake env lean --run tools/uniform_pair/BenchShared.lean row
```

## 7. 固定双栈机版

[冻结定理入口](../../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair.lean) 及其 26 个辅助模块来自源提交 `R0107`。研究版来自 `R0296`，适配仓库内原有的 Uniform 导入路径。两套证明可以同时构建。因存在同名声明，固定双栈机版和研究版、ABCD 版应分文件导入。

- [Algorithm](../../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/Algorithm.lean) 给出共享幂筛选和单模数选择。[Program](../../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/Program.lean) 的 `bitShared` 用有界循环实现等价的布尔判断，不假设哈希表能在双栈机上常数时间查询。
- [FastRow](../../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/FastRow.lean) 的 `binSquare` 和 `binTwist` 分别处理对称平方和乘线性因子。[Decision](../../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/Decision.lean) 的 `UniformPair.Flow.uniform` 给出最终机器对。
- 一位证书和统一多项式时间上界成立。位竞速原有的固定机器保持不变。若要替换它，仍须证明新的逐位时间界并接入 E、F。

[固定机器复验脚本](../../tools/uniform_pair/verify_formal_single.sh) 使用 [独立检查文件](../../tools/uniform_pair/CheckFormal.lean) 核对 12 项公理依赖、4,704 组共享幂对照、480 组循环幂与同余对照以及两个选模样例。脚本逐个重放 26 个辅助模块，最后通过硬链接单独重放入口，避免按前缀重复检查所有子模块。需要 Bash 和支持硬链接的文件系统。

```bash
lake build Conjectures.PrimeCertificates.UpperUniformPolynomialPair
bash tools/uniform_pair/verify_formal_single.sh
```
