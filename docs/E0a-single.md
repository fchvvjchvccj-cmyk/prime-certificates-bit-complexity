# E0a　单模数方法能省哪些步骤

[总览](E0a.md) · [可执行入口](../BitRace/EF/Criterion/SingleDecision.lean) · [联合判据](../BitRace/EF/Criterion/SingleFast.lean) · [对照脚本](../tools/e0a/single.py)

## 结果与边界

基线是协作仓库本地 `R0001` 的统一多项式时间机器对研究。原样引入 [UniformPairResearch](../lean/Conjectures/PrimeCertificates/UniformPairResearch) 下的 `SharedPowers`、`SelectModulus`、`BalancedOrbit` 和 `SingleCriterion`。冻结的机器与命题没有改动。下面所有新定理都位于 `BitRace.EF.Criterion` 下。

- `Single.decidePrime_iff` 对每个自然数给出确定性、有限、零误判的算法。可从辅助模数开始工作，不需要分解 $n-1$。
- `Single.factored_iff` 接收另一路提供的小素模数 $r$ 与可有重数的 $r-1$ 因子表。程序重新检查表和素性。选模失败可以拒绝，不会误接收。它不保证任意选择都成功。
- `Single.scan_only` 在 $b\ge2^{20}$ 时省去独立试除和完全幂测试。保留的条件是 $n\ge2$、$0<r<n$、$\gcd(n,r)=1$、$\operatorname{ord}_r n>\lfloor(b+10)^2/12\rfloor$，以及下面全部平移行。`Single.reduced_iff` 从 $b\ge8$ 开始，仍需排除完全幂。
- `Single.separate_rows` 证明老行数下即使每行只收一步也超支。`Single.one_row` 证明改进后一次完整的 $rb$ 位行写入，或者每个平移单独收取 $b$ 步，已经超过 $U+C$，适用于 $b\ge\max(65,C)$。前者的假设是实际写入，后者需要各自独立的收费位置。这里没有排除按公式压缩、跨行共享或省略中间行的实现。

## 1　实际算法

记 $b=\operatorname{size}(n)$。设
$$
 L(b)=\left\lfloor\frac{(b+10)^2}{12}\right\rfloor,\quad
 h(b,t)=1+\left\lfloor\frac{(b+1)(\lfloor\sqrt{3t}\rfloor+1)}6\right\rfloor,\quad
 M(b,t)=h(b,t)+\operatorname{size}(t).
$$

`decidePrime` 在 $b<65$ 时使用已有的 `UniformPair.algorithm`。其他输入按以下步骤执行。此为算术伪代码，数组均需在实际机器上实现。

```text
B ← 1 + floor_sqrt(L(b))
从 B²+1 到 cap(b,B²) 用原 shared 查找模数，未命中返回右端点
检查范围、互素和 shared 结果，失败拒绝
若 b < 2^20，在 e=2..b 上运行 rootTest，命中则拒绝
对 a=1..M(b,r)
    x ← X+a
    y ← x^(n−1) mod (n, X^r−1)
    若 y 各项系数之和 mod n 不等于 1，拒绝
    若 y·x mod (n, X^r−1) 不等于 X^(n mod r)+a，拒绝
接受
```

最后一行的右式也按相同的环约化。原 `lin n r (n-a) 1` 就能装入正平移，`vecPow` 计算前驱行，`conv` 得到终行。`stream_eq` 允许按需扫描，首次失败即终止。奇数的标准二进制幂在最后乘底数前已经有前驱行，求和仍要读取、相加并约化。偶数也可直接跑上述通用定义。`cap_lt`、`picked` 使用原先的最小公倍数论证，在素数上一定找到合格模数。只对素数证明选中成功已经足够，任意合数必须先过显式条件才能进入接受分支。

另一路 `factored` 用 `UniformPair.algorithm` 核验 $r$ 以及表中每个因子，并比较乘积是否为 $r-1$。`Single.smallOrder` 从 $x=n\bmod r$ 在小域求阶，顶幂因费马定理已知。左右质量 $A,B$，左递归用 $x^B$，返回 $\ell$，右递归用 $x^\ell$，返回 $d$，合并为 $\ell d$。叶子不做模幂，也没有互素证据合并。`erase`、`actual`、`permit_iff` 证明这一替换。`log_cost` 给出的内部模乘上界为
$$
 2\lfloor\log_2(r-1)\rfloor\,(\operatorname{size}(|l|)+1),\qquad |l|\le\lfloor\log_2(r-1)\rfloor .
$$
这不含取得候选、分解、认证、计算 $n\bmod r$ 和保存父节点。参考实验线性枚举素数并试分解小整数，不能据此推断所有输入都能便宜选模。

## 2　从正平移消除试除

[SingleOrbit](../BitRace/EF/Criterion/SingleOrbit.lean) 保留原来的子集插值，注意只需让平移常数在最小素因子 $p$ 上互异。[SingleRows](../BitRace/EF/Criterion/SingleRows.lean) 证明 $X=1$ 时循环约化不改变值，前驱行的系数和为 $(1+a)^{n-1}\bmod n$。如果 $p\le M+1$，第 $p-1$ 行将要求 $0=1$ 在 $\mathbb F_p$ 成立。反向由 $1+a<n$ 和费马定理成立。`criterion` 是旧门槛下先单独去掉试除的对照，主程序进一步使用新门槛。

## 3　把阶门槛降为约十二分之一

[伯恩斯坦原文第 6 至 8 节](https://cr.yp.to/papers/aks.pdf) 讨论了重复因子、Lenstra 的指数平衡及 Minkowski 差体方法，还有较强的分式优化。本处不主张首次发现这类加速。以下给出与原协作程序兼容的纯整数证明，用实际轨道点数，避免实数格面积近似和关于最优模数分布的猜测。

设有不同的素因子 $p,q\mid n$，$p$ 最小，$u=n/p$。对 $r$ 次本原根 $z$，考虑 $z^{u^i p^j}$ 的不同取值数 $t$，$0\le i,j<r$。对角线上是 $n$ 的幂，故 $L(b)<t\le r$。设 $A=\operatorname{size}(u)$、$B=\operatorname{size}(p)$，有 $A+B\le b+1$。取 $h=h(b,t)$。

- [Hexagon.meet](../BitRace/EF/Criterion/Hexagon.lean) 把三份 $[0,h)^2$ 的整数点单射到 $0\le x,y<2h,\ h\le x+y<3h$。前两份分别只平移一条轴，第三份把和小于 $h$ 的点同时平移两轴，其余不动。
- $3h^2>ABt$。每点标上 $x\bmod A,y\bmod B,u^{\lfloor x/A\rfloor}p^{\lfloor y/B\rfloor}\bmod r$。有两点同标。除去公共指数后，一边或两边可能变为 1，但正、负差各自的总位权都严格小于 $2h$。因此得到两个模 $r$ 同余且小于 $2^{2h}$ 的不同整数幂积。不同性由 $q\ne p$ 和 $q\mid u$ 保证。
- [SingleScale](../BitRace/EF/Criterion/SingleScale.lean) 证明 $4\le m=M(b,t)<t$ 且 $\binom{2m}m>2^{2h}$。只用 $0,\ldots,m$ 这些常数，$m\le M(b,r)$。正平移条件在特征 $p$ 下消去一次 Frobenius，可传播到所有幂积。
- [SingleMultiplicity](../BitRace/EF/Criterion/SingleMultiplicity.lean) 用 `Sym (Fin (m+1)) m` 选取恰好 $m$ 个可重复的线性因子。若两个积在 $z$ 同值，则在 $t$ 个点同值，次数小于 $t$，由插值相等。比较根的多重集得选择相同。于是两个不同幂积给出的幂函数在超过自身次数的点同值，矛盾。

[SingleProof.via_second](../BitRace/EF/Criterion/SingleProof.lean) 表明合数上只需有另一个不同的素因子。之前的完全幂排除是取得这个结论的一种方式。

## 4　用同一组系数和排除素数幂

[计数](../BitRace/EF/Criterion/SmoothCount.lean) · [显式余量](../BitRace/EF/Criterion/SmoothRange.lean) · [分数与提升](../BitRace/EF/Criterion/SmoothRatio.lean)

令 $H=\lfloor b^2/12\rfloor$，$W=\operatorname{size}(H)$，$N=\pi(H)$，$k=\lfloor\log_H(n-1)/2\rfloor$。已证 $H\le M(b,r)$。若所有行通过，每个 $q\le H$ 的素数都满足 $q^{n-1}=1\bmod n$。从这些素数取两个互不相交、各有 $k$ 项的子集，每组取积组成既约分数。交叉乘积至多为 $H^{2k}<n$，所以不同分数给出不同的模 $n$ 单位根。若唯一素因子为 $p$，这些根模 $p$ 仍然互异。两个根的比 $x$ 若等于 1 模 $p$，则 $\sum_{i=0}^{n-2}x^i\equiv n-1\bmod p$ 为单位，几何和消去给出 $x=1\bmod n$。

`Smooth.capacity` 在 $b\ge2^{20}$ 证明
$$
 \left[\binom Nk\binom{N-k}k\right]^2 > n.
$$
中心二项式的素因子幂上界给 $H\le W(N+1)$。配对 $i$ 与 $k+1-i$ 得 $2^k k!\le(k+1)^k$。取 $J=\lfloor3b/10\rfloor$，由 $(k+1)J\le2(N-2k+1)$ 得两个二项式都至少 $J^k$。再由 $20J^2\ge21H$、$k\ge20W$、$(21/20)^{20}>2$ 得 $J^{2k}>H^{k+1}\ge\sqrt n$。最小素因子至多 $\sqrt n$，不够容纳这些分数，故必有第二个素因子。此处只排除了单一素因子的合数，混合完全幂直接应用前节论证。分数、素数表和二项式均不进入核验器。

## 5　同一输入的算术对照

旧选择器按 $b$ 小步和大步搜索，新选择器按 $1+\lfloor\sqrt L\rfloor$，素模选择器从 $L+1$ 开始找合格素数。输入为 $j2^s+1$，最后一项为二幂阶见证。幂次数仅计求阶内模乘。大整数的分解和认证无免费假定。

| $b$ | $(j,s,a)$ | 原 $r$ / 行数 | 新 $r$ / 行数 | 选中素模 $r$ / 行数 | 末轮 / 累计小模乘 | 写一行 $rb$ | $V(b)$ |
|---:|---|---|---|---|---|---:|---:|
|65|149,57,3|4231 / 4224|503 / 439|503 / 439|14 / 99|32,695|2,145|
|128|697,118,3|16411 / 16383|1619 / 1517|1601 / 1517|36 / 72|204,928|10,564|
|512|8263,498,3|262217 / 262143|22859 / 22417|22727 / 22417|37 / 166|11,636,224|176,048|
|2048|131739,2030,5|4194403 / 4194303|354037 / 352106|353053 / 351765|75 / 467|723,052,544|2,804,028|

128 到 768 的 641 个整数，对两个选择器得到的不同模数去重后有 939 组。156 组通过，780 组在系数和失败，3 组过系数和后在多项式处失败。对照试除全部符合。65 位素数实际跑完 439 行、28,096 次循环平方和 1,756 次乘线性式。65 位奇合数 $2^{64}+1$ 第一行过系数和后多项式失败，$21441637835171954689$ 第一行系数和失败。若逐次完整写出各行，三例写位分别至少为 976,011,140、2,023,775、4,403,880。128、512、2048 位仅计算选模、精确参数和计数，没有执行完整多项式判定。单个大素数的分数计数在 65 位不足，在后面三例足够。它们不改变统一阈值。

## 6　复现

本阶段起点 `R0087`。在独立盘 `${WORKDIR}` 使用锁定的 Lean 4.36.0 和 Mathlib。`lake build` 通过 385 项，`BitRace/ShortRace.lean` 入口严格编译，`bash tools/bit-race-d3/check.sh --replay` 审计 193 模块、5,472 个声明及 8 个独立定理，仅用原来三个白名单公理。共重放 194 项。输入 `../inputs/e0a-single.tar` 的 SHA-256 为 `原校验值已省略`。日志 `../logs/{build,strict,replay}-single.log`，检查点 `../checkpoints/single{,-audit}.sha256` 已核。脚本另传后执行 `python3 -B -u tools/e0a/single.py --stop 768`，记录 `../logs/single-int.log` 与 `../checkpoints/single-int.sha256`。

## 7　逐系数压缩也要付费

复核时协作库 `main` 为 `R0001`，生成分支 `R0104`。它们的 `UniformPairResearch` 源码树均为 `R0105`，`UpperUniformPolynomialPair` 均为 `R0106`。后者与研究台证明工作树 `R0107` 相同。机器版的 `Flow.bitShared` 仍用有界循环，`Flow.trial` 检查到选中的模数，`Flow.rows` 的对称平方与线性移位节约了算术。研究版大小步的调用数、机器版的步数和下面系数的实际位长是三种不同的量。

### 7.1　第一次越过模数前的行

[RowPrefix](../BitRace/EF/Criterion/RowPrefix.lean) 中 `crosses` 允许共享指数。若指数从 1 起，后继由两个正前驱相加，一旦到达 $r$ 或更大指数，某个前驱满足 $t<r\le2t$。二进制左到右的合并操作有 `binary` 给出的 $t<r\le 2t+1$。此时尚无绕回，`vector` 把 `vecPow` 的第 $i$ 项和 $c(X+a)^t$ 的系数对应起来。这里 $p$ 是输入素数，$c\ne0$ 可以是任意共同缩放，$t<r<p$。

把第一行取作 $a=1$。允许用更小的负代表，记 $m_i$ 为最小绝对值，$w_i$ 为其二进制位长。对于负平移 $a=-1$，二项式只多交替符号，最小绝对值相同。[RowSigned](../BitRace/EF/Criterion/RowSigned.lean) 的 `grow` 用相邻二项系数比证明，当 $4(i+1)\le t$、相邻位长均不超过 1850 且 $2t2^{1850}\le p$ 时，同余可以提升为整数等式
$$
 (i+1)m_{i+1}=(t-i)m_i,\qquad m_{i+1}\ge3m_i.
$$
提升时先平方抵消未知符号，再用两边非负且和小于 $p$ 排除同余于相反数。所有这些系数都非零。

[RowCost](../BitRace/EF/Criterion/RowCost.lean) 的 `segment` 和 `wing` 先给出每 50 项至少 1850 位的下界。进一步令 $L_i=\mathrm{size}(m_i^2)$，$P_i=\max(144-L_i,0)^2$。小项相邻时 $L_{i+1}\ge L_i+3$，若下一项大则下一势为零，若当前项大则本次开销已足以支付最坏势增量。`amortize` 证明
$$
 840+P_{i+1}\le12w_i+P_i.
$$
于是只取 $k=\lfloor t/4\rfloor$ 个系数就有 $\sum_{i<k}w_i\ge70k-1728$。当 $t\ge4b^2$ 时直接用每项至少一位。否则 `space` 保证 $2t2^{1850}\le p$。由 $r>L(b)$、$r\le2t+1$ 知 $b^2\le24t+12$。`signed_quarter` 证明 $b\ge2048,\ C\le b$ 时，这段位长本身严格超过 $U(b)+C$。`any_signed` 允许代表元任意加减模数，只要每个实际整数的二进位都被逐位写出。无需为符号、边界、前导零、后四分之三或再次读入收费。

### 7.2　允许局部块使用任意码表

相邻系数的比值对任意非零平移 $a$ 有效。当 $t+1<p$，`neighboring` 从一对相邻系数可唯一反求其序号。将行分成 $m=\lfloor t/S\rfloor$ 块，$S\ge2$。允许在这行专门选码表，长度小于 $L$ 的标签最多解出 $D$ 种不同的开头两项。[RowCode](../BitRace/EF/Criterion/RowCode.lean) 的 `dictionary` 得到
$$
   Lm\le T+LD.
$$
只要标签本身和固定控制能决定这两项，$D$ 可以计入所有状态与短二进制串。`local_code` 取 $L=48S$，$b\ge\max(65,C,48S(D+2))$ 时有 $U(b)+C<T$。这排除了固定大小、可独立解码的局部块编码。若解码器还可使用位置、前面任意大的上下文，或整个向量只存一个公式，以上短标签数前提需要另证。这里没有得出任意压缩都超时的结论。

### 7.3　实际取值

[脚本](../tools/e0a/row_cost.py) 用二项递推、抽查直接二项式与行和恒等式重建第一平移中的一个中间行。旧选择器取指数 $p$，改进选择器取 $p-1$，都取首次越过 $r$ 之前的前缀。符号、索引及零填充全部免收。以下是输入 `131739·2^2030+1` 的位数统计。

| 选择器与缩放 | $r$ | $t$ | 最短符号代表的全段 | 只存对称半段 | 超过 1850 位的项数 |
|---|---:|---:|---:|---:|---:|
| 原选模，单位缩放 | 4,194,403 | 2,107,824 | 4,310,265,176 | 2,155,133,611 | 2,107,585 |
| 改进素模，单位缩放 | 353,053 | 263,478 | 538,489,663 | 269,245,854 | 263,173 |
| 改进素模，乘 $2^{b+2}$ | 353,053 | 263,478 | 538,525,165 | 269,263,605 | 263,199 |

$V(2048)=2,804,028$。这些是实际整数位长，并未实跑整个 2048 位判定。云端命令 `python3 -B -u tools/e0a/row_cost.py`，日志 `../logs/row-storage.log`，检查点 `../checkpoints/row-storage.sha256`。Lean 编译、重放与版本记录并入[按需报告](E0a-prefix.md)。
