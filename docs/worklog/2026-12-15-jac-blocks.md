# 素性竞速文献复核与分块阶乘方案

2026-12-15 · `L-prime-certificates-faster-uniform-bit-race` · [研究桥接索引](../RESEARCH-PRIME-BRIDGES.md) · [核对脚本](../../tools/race_jac_blocks.py)

**供独立复审的结论。** 在快速整数和多项式运算的位复杂度模型下，下面的候选算法对每个充分大的素数给出期望 $b^{18/5+o(1)}$ 的制证费用，对每个充分大的输入和任意证书给出同阶的确定性核验上界。$b$ 是输入位长。没有使用 GRH 或对输入素数取平均。该结论是纸笔推导，尚未独立审稿或在 Lean 中核验。**冻结题的逐位双栈预算仍未解决。** 此处不主张首次发现或已改写文献纪录。

## 1. 与并行研究及文献的关系

[统一制证第 36 轮](2026-12-15-split-order.md)的 [`race_period.py`](../../tools/race_period.py)、[`race_split_test.py`](../../tools/race_split_test.py) 的源码基线是 `R0438`。并行研究已提出按真因子大小分段、两次用平均分布定理选导子和取高斯周期子域，报告中的阶段估算为 $3.8$。以下沿用共同框架，**新增的是用光滑移位素数限制子域次数、把逐项求和换成分块阶乘反演、把大矩阵求逆换成迹配对、用倍增取范数，并据此重新平衡参数**。没有覆盖或修改在研验证器。第 2 至 6 节给出完整的替代论证，以便核对哪些前提实际起作用。

- [Bernstein 2007，定理 3.2、5.2 及第 6 节](https://cr-yp-to.viacache.net/primetests/quartic-20060914-ams.pdf#page=4)给出 Kummer 证书和扩域参数。这里仅用它排除小素因子，以非对称的两个指数上界取代全域阈值。
- [Qin–Sun 预印本，第 2、4 节](https://arxiv.org/pdf/2612.17054#page=7)给出周期基、极化的 Stickelberger 作用和理想碰撞。其近三次定理明确保留 GRH。这里不调用该定理、条件导子供应或格约化。本文的半次数允许为偶数或合数，行列式用全部奇特征而非假设群环为域。另见本地[第 35 轮](2026-12-14-minus-order.md)。
- [Vaughan 的 Bombieri–Vinogradov 讲义第 3 页](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)给出带 $\sqrt{x}Q\log^6(xQ)$ 的平均误差。这里的模数接近平方根，不能直接用只按固定 $\theta<1/2$ 陈述的 [Lean 主定理](https://github.com/kimihiro64/bombieri-vinogradov)。后者若仅作黑箱，可以改用第 7 节的宽松参数。
- [Bostan–Gaudry–Schost，SIAM J. Comput. 2007](https://doi.org/10.1137/S0097539704443793)讨论多处递推值的快速计算。[Tal，ECCC TR26-211](https://eccc.weizmann.ac.il/report/2026/211/)研究从 Jacobi 和恢复阶乘比。这里反向使用阶乘表恢复 Jacobi 和，所需的分块证明见第 4 节，无需该预印本对特殊除数或平均输入的保证。

以下 $\lg=\log_2$，$W=\lceil\lg(2b)\rceil$，$\widetilde O$ 隐去 $b$ 的多对数因子。实幂门槛用有理指数和整数开根向上取整，选区间的下端向上、上端向下取整，最大素因子的筛选门槛可取 $\lfloor Y^{0.30}\rfloor$。另取 $Z=2^{\lceil\sqrt W\rceil}=b^{o(1)}$ 以吸收任意固定对数幂。设置

$$
 U=\lceil b^{3/5}\rceil,\quad D_0=\lceil b^{2/5}\rceil W^4,\quad
 Y=\lceil b^{9/5}\rceil Z^{12},\quad X=Y^2 Z^2,\quad
 P=\lceil b^{4/5}\rceil .
$$

验证器同时执行两项检验，第一项排除 $q\mid n$ 且 $\lg q\le U$ 的情形，第二项排除更大的 $q$。$q$ 始终是证明中的变量。程序不分解 $n$ 或 $n\pm1$。先处理 $n<5$、偶数、完全幂，后文假设 $n$ 奇且不是完全幂。对每个指数 $2,\ldots,b$ 二分开根，用带截断的快速幂检查，合计 $\widetilde O(b^2)$ 位费用。

## 2. 小因子段只要 $b^{8/5+o(1)}$ 的次数

按 $k=1,2,\ldots,b$ 枚举，将满足 $l-1\mid k$ 的素数 $l$ 按升序相乘，到首次

$$e\ge 16k^2bU$$

就停。对选中的 $k$，有 $e<16(k+1)k^2bU$。Bernstein 定理 5.2 证明所用的数论引理给出某个 $k=b^{o(1)}$，使全部这些素数乘积至少 $b^3$，故搜索实际在 $b^{o(1)}$ 内结束。此搜索只看 $b$。验 $\gcd(n,e)=1$，因 $n>k+1$ 时若失败则有真因子。于是 $e\mid N-1$，其中 $N=n^k$。$e$ 的分解已经知道。

证书为 $2k$ 个定宽 $b$ 位整数，分别是首一 $k$ 次多项式 $f$ 除首项外的系数和元素 $a$ 的系数，均须小于 $n$。在 $R=(\mathbb Z/n)[T]/f$ 中令 $z=a^{(N-1)/e}$。要求 $z^e=1$，$1-a$ 与各 $z^{e/l}-1$ 都是单位。可对乘法矩阵用带单位主元的消元并回代检查逆元，缺主元就拒绝。素数端需要的是域上可逆矩阵能完成消元。最后在 $R[x]/(x^e-a)$ 验

$$ (x-1)^N=zx-1. $$

**可靠性。** 假设 $q\mid n$ 为素数且 $\lg q\le U$。取 $f\bmod q$ 任一不可约因子得到域 $K$，$Q=|K|=q^j,\ j\le k$。在 $K$ 中 $z$ 的阶恰为 $e$，故 $e\mid Q-1$。再取 $x^e=a$ 的任一几何根 $\xi$。因 $\xi\ne0$，存在 $c$ 使 $\xi^Q=z^c\xi$。令 $y_i=z^i\xi-1$，均非零。将顶验代入 $z^ix$，得 $y_i^N=y_{i+1}$，而 $y_i^Q=y_{i+c}$。

$y_0,\ldots,y_{e-2}$ 的 $2^{e-1}$ 个子集乘积互异。否则由 $N$ 次幂平移可在 $e$ 个不同点 $z^j\xi$ 上得到同一个次数至多 $e-1$ 的差多项式为零，因式分解唯一性迫使两个子集相同。取

$$
 0\le i\le\lfloor(e-1)/(2kb)\rfloor,\qquad
 0\le j'\le\lfloor(e-1)/(2kU)\rfloor .
$$

格点数大于 $e$，两个不同点的 $i+cj'$ 模 $e$ 相同。对应的 $N^iQ^{j'}$ 是不同的整数，因为 $n$ 还有一个不同于 $q$ 的素因子。两数都至多 $2^{e-1}$，故差的绝对值严格较小。所有子集乘积都是这个差次的单位根，矛盾。这里两个分母都保留因子 2，避免直接用 $N,Q$ 时把两个对数预算重复花掉。

**完备与重试。** 当 $n$ 为素数，随机首一 $f$ 不可约的比例至少 $1/(2k)$，由有限域不可约多项式计数得出。此时非零 $a$ 给出满阶 $z$ 的比例为 $\varphi(e)/e$，按不同素数从小到大排列可下界为 $1/(1+\lg e)$。顶验由域的 Frobenius 自动成立。每次读恰 $2kb+2$ 个公平位，按模 $n^{2k}$ 后用 $n$ 进制取出系数，每个向量的质量至少均匀质量的 $3/4$。发生失败也付整次自验的上界，期望尝试数 $b^{o(1)}$。固定尝试只有有限个等长叶，成功后才写证。独验不信任 $f$ 的不可约性。证书位长 $2kb=b^{1+o(1)}$。读取完定宽字段后再查一个结束符，超长后缀直接拒绝。

在次数 $e$ 方向用快速多项式乘法，次数 $k$ 方向即使朴素处理也只损失 $b^{o(1)}$。按两个首一关系约化，指数位长至多 $kb$，一次自验或独验共 $eb^{2+o(1)}=b^{18/5+o(1)}$ 位操作。

## 3. 每个输入都能选到大阶且次数足够小的子域

**为何重选导子。** 若只让 $r-1$ 有一个接近 $\sqrt r$ 的素因子，两个备选子域都可能有 $D=b^{0.9+o(1)}$。沿用 $P=b^{0.8+o(1)}$ 时，仅按 $PDb^2$ 给长幂计费就会到 $3.7$ 次。把雅可比和求得更快无法单独补上这一项。

**使用移位素数。** [Baker–Harman 1998 定理 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa83/aa8342.pdf#page=1) 取位移 1，给出至少 $Y/(\log Y)^{C_1}$ 个素数 $r\le Y$ 使 $r-1$ 的最大素因子至多 $Y^{0.2961}$。这里只要 $Y^{0.30}$，也可参见 [Lichtman 定理 1.1](https://arxiv.org/pdf/2211.09641#page=1)。不要求 $r\equiv3\bmod4$。去掉 $r<Y/Z$ 以及有 $a>Z$ 使 $a^2\mid r-1$ 的情形，损失至多 $Y/Z+\sum_{a>Z}Y/a^2=O(Y/Z)$。余下 $r$ 满足

$$
 r-1=2^u A B,\qquad
 A=\prod_{l\ {\rm odd},\ v_l(r-1)=1} l,\qquad
 2^u B\le 2Z^3 .
$$

因为 $\prod_l l^{\lfloor v_l(r-1)/2\rfloor}\le Z$，重数至少二的各部分都被这个乘积的三次方控制。单独出现的一份 2 另外保留。

**对固定的任意 $b$ 位 $n$ 排除低阶。** 去掉 $r\mid n$ 及 $n$ 在 $(\mathbb Z/r)^\times$ 中阶至多 $2Z^3D_0$ 的 $r$。它们均整除

$$ n\prod_{1\le j\le 2Z^3D_0}(n^j-1). $$

仅用于计数，不构造这个大整数。其位长 $O(bZ^6D_0^2)=o(Y/(\log Y)^{C_1})$。这个估计对 $n$ 一致，故不怕 $n$ 在此前所有小导子上都完全分裂。

**投影不能丢阶。** 令 $A'$ 为 $A$ 中整除真实模 $r$ 阶的那些素数之积。由上段 $A'>D_0$。对每个 $l\mid A$ 检查 $n^{(r-1)/l}\ne1\bmod r$ 即能认出它们。若存在 $l\mid A'$ 且 $l\ge D_0$，只取该 $l$ 为 $M$。否则顺序累乘到首次 $M\ge D_0$，则 $M<D_0^2$。设

$$
 D=2^u M=2m,\qquad h=(r-1)/D,\qquad
 d=\operatorname{ord}_{\pm,r}(n^h).
$$

$h$ 为奇数，与 $M$ 互素，故 $M\mid d$，因为幂 $h$ 和正负商都不会消去 $M$ 中的奇素因子。验证器仍重算 $d$。现在
$D\le 2Z^3\max(Y^{0.30},D_0^2)=b^{4/5+o(1)}$，
$d\ge D_0$。令 $H$ 为模 $r$ 乘法群中阶为 $h$ 的子群。因 $-1\notin H$，$K=\mathbb Q(\zeta_r)^H$ 是次数 $D$ 的循环 CM 域，复共轭记作 $\tau$。

**辅助素数供应。** 对模 $r\le Y$ 的余一类在 $[X/2,X]$ 用上引 Vaughan 估计，$Q=Y,\ \sqrt X=YZ$，误差的对数幂任取 $A>C_1+2$。素数幂去权前总修正为 $O(Y\sqrt X\log X)$ 以内。若某模数的素数不足 $P$ 个，因 $P\log X=o(X/Y)$，其加权误差至少是常数倍 $X/Y$。故坏模数为 $o(Y/(\log Y)^{C_1})$，仍可选出合适 $r$ 使有至少 $P$ 个 $p\equiv1\bmod r$。按顺序取前 $P$ 个，查验 $p\nmid n$，在 $n>X$ 时违反者给出真因子。所选素数在全分圆域中分裂，可直接求和。这里平均的是辅助模数。先扣除对固定 $n$ 的坏集合，才得出每个输入的保证。

**搜索费用。** 筛到 $X$ 并按 $r$ 枚举 $1+jr$，总次数 $O(X\log X)$，无需对每个 $r$ 扫全表。在顺序存储模型也可将筛的所有倍数、余类请求按整数键排序归并后再按 $r$ 排回。分解 $r-1$ 可试除至平方根。每个候选的 $n\bmod r$ 用 $\widetilde O(b)$，朴素循环算阶也仅 $\widetilde O(Y^2)$ 总量。后续仅对选中的一个 $r$ 构造子域。此段共 $b^{18/5+o(1)}$ 位操作。$Z$ 和各常数很大，未给出实用起点。

## 4. 不逐个枚举有限域元素也能恢复全部整数系数

这是 [`jacobi_blocks`](../../tools/race_jac_blocks.py) 对 [`symbol(p,r,r)`](../../tools/race_jac.py) 的替代。$p,r$ 由筛表确定为素数，$r$ 为奇数，$k=(p-1)/r$ 在本节为局部记号。取第一个使 $w=i^k\not\equiv1\bmod p$ 的 $i\ge2$，最多试到 $k+1$，因 $X^k-1$ 至多有 $k$ 个根。$w$ 精确 $r$ 阶。定义 $\chi(x)=\zeta_r^j$ 当 $x^k=w^j$，零处定义为零。

令整数多项式 $C(T)=\sum_{j=0}^{r-1}c_j T^j$ 按 $x\ne0,1$ 时 $\chi(x)\chi(1-x)$ 的指数计数。$J=C(\zeta_r)$。除零频 $C(1)=p-2$ 外，对 $1\le a<r$ 有

$$
 C(w^a)=\sum_{x\in\mathbf F_p}x^{ak}(1-x)^{ak}=
 \begin{cases}
 0 & 2a<r,\\
 -\binom{ak}{(r-a)k} & 2a>r
 \end{cases}\quad\bmod p .
$$

展开后指数区间只可能包含一个正的 $p-1$ 倍数，且 $k$ 偶，故得负号。大半侧的二项式非零。**每个 $c_j$ 介于 0 与 $p-2$ 之间**，所以对全部 $r$ 个点反演后取最小非负剩余，恰好恢复整数计数。只知道非零频率会留下全一向量的不确定性。脚本以 $-aj=((a-j)^2-a^2-j^2)/2\bmod r$ 做一次循环卷积，末尾除以 $r$。

需要的阶乘全在 $0,k,2k,\ldots,rk$。将每段长 $k$ 的连乘拆成 $\lfloor\sqrt p\rfloor$ 长的整块和二进制短尾。对每种长度 $L$ 用乘积树建 $\prod_{i=1}^L(T+i)$，在该长度的所有起点一次多点求值。全部长度之和 $O(\sqrt p)$，点数 $O(\sqrt p+r\log p)$，再乘前缀。包括最初找 $w$，总成本

$$
 \widetilde O(\sqrt p+r+p/r).
$$

这里 $p\le X,\ Y/Z\le r\le Y$，三项均为 $b^{9/5+o(1)}$。全部 $P$ 个和只用 $b^{13/5+o(1)}$。逐项求和的对应预算却是 $PX=b^{22/5+o(1)}$，会直接超标。

**范数。** 取 $H$ 的生成元 $g$，用 $B_j=\prod_{i<j}\sigma_{g^i}J$。按 $B_{2j}=B_j\sigma_{g^j}B_j$ 和 $B_{2j+1}=B_{2j}\sigma_{g^{2j}}J$，在模 $n$ 的 $T^r-1$ 循环卷积环内倍增，最后送至 $\Phi_r$ 商。$B=B_h$ 是 $J$ 的相对范数。每个 $p$ 用 $\widetilde O(rb)$，全部 $\widetilde O(Prb)=b^{18/5+o(1)}$。计算 $B^n=\sigma_n B$ 时只在子域内做长幂。

## 5. 用迹配对避开 $D$ 阶矩阵的一般求逆

令 $\eta_i=\sum_{a\in C_i}\zeta_r^a$，其中 $C_i$ 遍历 $H$ 的陪集，$\eta=\eta_0$ 对应 $H$。非零指数的 $r$ 次单位根构成全域整基，取 $H$ 不变元即得到周期整基。循环数组落到该基的坐标为各陪集系数减掉零次系数。生成元及代表可朴素搜索，$O(r^2)$ 次小整数运算仍在预算内。

**先在整数上做前 $D$ 次幂。** 从 $1$ 开始，反复乘 $H$ 的指示多项式，按 $T^r-1$ 折回。第 $i$ 次的整数系数非负、总和 $h^i$，只需 $O(1+i\lg(2h))$ 位。因此全部幂列只用 $\widetilde O(rD^2)$，而非每一层都用 $b$ 位。保留在周期基上的列。$\mathrm{Tr}(\eta_i)=-1$，用列和及 Newton 恒等式得到
$f(Z)=\prod_i(Z-\eta_i)\bmod n$，并检查 $f(\eta)=0$。此 $f$ 与小因子段的多项式无关。

**素数上不会退化。** 任意不同周期的差非零，其范数绝对值至多 $(2r)^D$。验证器预先检查 $n>(2r)^D$，渐近成立，因为 $D\log(2r)=o(b)$。当 $n$ 为素数，任意模 $n$ 的几何点上各周期互异，否则相应范数被 $n$ 整除。故幂基可用且 $f'$ 在商中为单位。合数上 Newton 分母或欧几里得算法主元非单位就拒绝，并检查 $f'$ 的逆元。

**换基公式。** 令 $-i$ 表示陪集 $-C_i$ 的编号（不代表编号求负）。迹的配对为

$$\mathrm{Tr}(\eta_i\eta_j)=r\,\mathbf 1_{C_j=-C_i}-h .$$

这是将全域迹按 $h$ 相除，$h^2$ 个指数对各贡献 $-1$，当两陪集相反时有 $h$ 项再各加 $r$。于是给定 $v$，可用 $O(D^2)$ 个模运算计算 $s_i=\mathrm{Tr}(v\eta^i)$，$0\le i<D$。写

$$
 A(Z)=\left[f(Z)\sum_{i=0}^{D-1}s_iZ^{-i-1}\right]_{\ge0},
 \qquad g=A(f')^{-1}\bmod f .
$$

方括号仅取非负次。展开 $\sum_j v_j/(Z-\eta_j)$ 于无穷远处，其中 $v_j$ 是 $v$ 的各共轭值，乘 $f$ 后在 $\eta_j$ 处得到 $v_j f'(\eta_j)$，故素数上 $g(\eta)=v$。**对任何 $n$ 都直接用已有幂列回代核对**。在合数上只用 $f(\eta)=0$ 和两次回代保证商环等式能送回真实周期环，不假定剩余环是域。把 $B$ 和 $\sigma_nB$ 换基后，验证 $B^n=\sigma_nB$。

一次性建列、Newton 和普通多项式扩展欧几里得共 $\widetilde O(rD^2+D^2b)$。每个和的双向检查及长幂共 $\widetilde O(D^2b+Db^2)$，后者用首一多项式的快速余式。普通多项式欧几里得总标量操作为二次，因为各轮次数降幅之和至多 $D$。因此建列为 $b^{3.4+o(1)}$ 以内，全部 $P$ 个和的换基为 $b^{3.4+o(1)}$ 以内，长幂为 $b^{3.6+o(1)}$ 以内。使用第 3 节的新次数界后，直接一次矩阵求逆的 $\widetilde O(D^3 b)$ 也在预算内。迹方法提供独立的换基校验和避免矩阵求逆的选择。

## 6. 大因子段的可靠性，含偶数半次数

以下证明只在一个固定真素因子 $q$ 上工作。写 $x=\lg q>U$，$y=n/q$。已排除完全幂，故 $q,y$ 乘法独立，即使 $q\mid y$。可预查 $q\ne r,p$ 所需的 $\gcd(n,r\prod p)=1$。全部 $p$ 必须按第 4 节重建，不能信任外来常数。假设全部顶验通过。

### 6.1 局部容量

记 $G=\mathrm{Gal}(K/\mathbb Q)$，$I=m/d$。在 $\mathcal O_K/q$ 的范数一单位中取 $L_q=\{z:z^n=\sigma_n z\}$。因 $q$ 不分歧，约化后可嵌入所有几何坐标的直积。$q$ 次幂是 $\sigma_q$ 且单射，消去它得 $z^y=\sigma_y z$。共轭给取逆。按 $\langle \sigma_n,\tau\rangle$ 分组，每组一个读数可定全组，至多 $I$ 组。

**注意实际轨道。** $\sigma_q,\sigma_y$ 在正负商中生成的子群可能比 $\langle\sigma_n\rangle$ 更大。令其阶为 $a\ge d$，实际组数为 $m/a$。取

$$
 0\le i\le\lfloor\sqrt{ab/x}\rfloor,\qquad
 0\le j\le\lfloor\sqrt{ax/b}\rfloor .
$$

点数大于 $a$。两个不同的 $q^iy^j$ 对应同一方向或互为共轭。两个指数各至多 $2^{2\sqrt{axb}}$，且不相等。单坐标是两指数之差或之和次的单位根。于是

$$
 \lg|L_q|\le (m/a)(1+2\sqrt{axb})
 \le I+2m\sqrt{xb/d}.
$$

这里用 $a$ 做碰撞、再靠单调性换回 $d$，直接在大小为 $d$ 的盒里碰撞可能不够。

### 6.2 赋值与核

在全分圆域，$J\bar J=p$。在 $\zeta_r\mapsto w^a$ 的模 $p$ 点，第 4 节公式表明 $J$ 在小半侧为零，大半侧非零。完全分裂与范数等式使非零赋值恰为一。取子域范数后，$B\bar B=p^h$。记 $U_p=B/\bar B$，则 $U_p$ 及其共轭均在模 $q$ 的 $L_q$ 中。选一个与 $w$ 对应的子域素理想 $\mathfrak p$，将同一个陪集的赋值相加，得

$$
 (U_p)=(\mathfrak p/\tau\mathfrak p)^\Theta,\quad
 \Theta=\sum_{C\in G/\langle\tau\rangle} e_C\,\sigma_C^{-1},\quad
 e_C=\sum_{a\in C}\operatorname{sgn}(r-2a).
$$

这里每对相反陪集只选一侧，$1\le a<r$，$\sigma_C$ 用该侧的任一代表。交换侧时系数和作用在负部分的符号同时反转。全体 $p$ 用同一个作用。选择相反的赋值编号只整体取逆或重排。

在负部分的有符号置换基上，$\Theta$ 为 $m$ 阶整数矩阵。按 $G$ 的全部奇特征对角化。特征值为 $\sum_{1\le a<r/2}\chi(a)$ 或以逆特征代替，重排 $2a\bmod r$ 得 $(\chi(2)^{-1}-2)B_{1,\chi}$，其中 $B_{1,\chi}=r^{-1}\sum_{a=1}^{r-1}a\chi(a)$。每个奇特征拉回后为素导子 $r$ 的非平凡本原奇特征，故 $B_{1,\chi}\ne0$（Dirichlet 非消失及函数方程，参见 [Qin–Sun 定理 2.1 的特征计算](https://arxiv.org/pdf/2612.17054#page=8)）。不需要 $m$ 为奇数。绝对行列式 $\Delta$ 非零且不超过 $r^m$，因为每个特征值绝对值至多 $r$。在代数闭包上范数一群为 $m$ 个乘法坐标，Smith 变换给出 $\Theta$ 的核至多 $\Delta$ 个几何点，含 $q\mid\Delta$ 的情形。

### 6.3 整理想计数与严格门槛

取每个 $p$ 上每对共轭理想的一侧，共 $mP$ 个不同范数为 $p$ 的素理想。重复允许，恰取 $t$ 个的乘积 $W_i$ 有 $\binom{mP+t-1}{t}$ 个。按普通理想类分组即可。周期整基的嵌入矩阵每项绝对值至多 $r$，故判别式绝对值至多 $(Dr^2)^D$。Minkowski 代表界和 $\zeta_K(2)\le\zeta(2)^D$ 得类数 $h_K\le (Dr^2)^D2^D\le r^{4D}$。

同类固定 $W_0$，写 $W_i/W_0=(v_i)$、$z_i=v_i/\bar v_i$。在 $q$ 上均可约化。$z_i^\Theta$ 与对应 $U_p$ 共轭的带符号乘积生成同一理想，各嵌入绝对值都为一，商为单位根。全分圆域单位根在 $\mu_{2r}$ 中，$n$ 为奇数使其也满足顶验。于是不同的 $z_i\bmod q$ 至多 $\Delta |L_q|$ 个。

若 $z=z_i/z_j\equiv1\bmod q$ 且 $z\ne1$，取 $\mathfrak a=\bar W_i W_j$。$(z)\mathfrak a=W_i\bar W_j$，故 $(z-1)\mathfrak a$ 是整的且被 $(q)$ 整除，推出

$$ q^{2m}\le N((z-1)\mathfrak a)\le 2^{2m}X^{2t}. $$

若 $z=1$，所选理想与共轭支撑不交，强制 $W_i=W_j$。故只要 $m+t\lg X<mx$，类内即单射。矛盾所需的另一个条件是组合量大于 $h_K\Delta |L_q|$。

为消除未知 $q$，验方以 $j=U,\ldots,b-1$ 覆盖 $j\le x<j+1$。令 $\lambda$ 为 $X$ 的位长，取

$$
 t_j=\min(mP,\lfloor mj/(2\lambda)\rfloor),\quad
 L_j=I+\lceil 2m\sqrt{(j+1)b/d}\rceil .
$$

逐档验 $j>2$ 且 $t_j-1>(4D+m)\operatorname{bitlength}(r)+L_j$。首式给 $m+t_j\lg X<mj$，第二式利用 $\binom{mP+t_j-1}{t_j}\ge 2^{t_j-1}$ 得严格矛盾。整数开根可先上整被开方数。各档复用同一批顶验。

**一致余量。** $t_j/m$ 的两个未取整候选除以 $\sqrt{(j+1)b/d}$，分别至少为常数倍的 $P\sqrt{D_0}/b$ 和 $\sqrt{UD_0/b}/\lambda$，依次至少为常数倍的 $W^2$ 和 $W$。且 $\min(P,U/(2\lambda))\gg b^{3/5}/W$ 足以吸收类数项、行列式项、$I$ 和取整。故全部档最终通过，有限起点不依赖未知的 $q$。两段没有留空，也无需把不同素因子上的见证拼接。

## 7. 总费用、备用参数和反例检查

| 项目 | 指数上界，均另有 $o(1)$ | 计算依据 |
|---|---:|---|
| Kummer 检验，含小扩域与随机重试 | 3.6 | $e b^{2+o(1)}$ |
| 两张素数表、选导子、算阶 | 3.6 | $X+Y^2+bY$，略去对数 |
| 恢复全部整数 Jacobi 和 | 2.6 | $P(\sqrt X+Y+XZ/Y)$ |
| 全域中取相对范数 | 3.6 | $Prb$ |
| 生成周期幂列、换基 | 3.4 | $rD^2+D^2b+PD^2b$ |
| 子域长幂 | 3.6 | $PDb^2$ |

这里统一采用快速位运算，含排序、乘法、除法与首一多项式快速约化。最后一步才失败也按全额付费。所有循环有输入确定的限长。小输入若纯公开选参失败、$n\le\max(X,(2r)^D,k+1)$、证书字段超界或数值门槛不足，可在读取证书前走试除的一位分支。以上证明给出所有充分大整数上无需该慢分支的保证，包括合数。遇到已发现的真因子、逆元失败、字段错误或顶验失败直接拒绝，不能由恶意证书触发慢分支。$n=0,1$ 单独拒绝。未给出有效实用起点。

**仅使用固定分布水平的退让。** 保留以上参数，将 $X$ 换成 $\lceil b^{3.65}\rceil$。充分大时 $Y\le X^{0.495}$，同样的桶计数可直接用固定水平的平均定理。阶乘段 $P(\sqrt X+Y+XZ/Y)$ 仍低于 3.65，筛表改为 $3.65+o(1)$。这只是便于对照形式化接口的版本，仍需光滑移位素数供应。

**建议优先挑错。** 核实选出的 $M$ 是否完整保留于投影阶，复查偶数 $m$ 时有符号矩阵的所有奇特征，并检查 $a>d$ 时不能把 $d$ 直接用作碰撞格的指数。若去掉光滑性、直接取接近平方根的子域，原参数只能给出 $3.7+o(1)$ 的长幂估计。若用逐项求和替代反演，原参数中这一项的预算升到 $4.4+o(1)$。这些是实现的上界变化，不是普遍下界。

## 8. 其他研究线能用到什么

- **Lucas、E0a。** [OpenAI 109](https://github.com/openai/math/blob/main/lean/docs/109.md)处理固定多带机上的一次整数乘法。[Anthropic 的机器证明索引](https://github.com/anthropics/formal-math/blob/main/eth/proof/PaperIndex.lean)和[计时说明](https://github.com/anthropics/formal-math/blob/main/eth/proof/README.md)可参考如何在 Lean 中写出同一程序、编码和步数。其多栈和多项式模拟的开销不能代入逐位双栈的常数预算。第 4 节倍增利用的是已知位置置换 $\sigma$，有 $B_{2j}=B_j\sigma^j(B_j)$。若要移植到轨道 $x_{i+1}=x_i^6$，必须低成本实现跳跃 $\sigma^j$。写成 $x\mapsto x^{6^j}$ 会重新引入长幂。未得到 $o(\ell b^2)$。
- **E3。** 这里的 $p$ 是从公开区间筛出的分裂素数，完全不需要 $p\mid(n\pm1)$。因此一般证书另有一条无此承诺的候选路径。无法由此推出原来要求的 $p\mid M,\ p^2\le M,\ p\equiv\pm1\bmod P$。原结构判据仍保留价值。尤其要区分生成器拒绝某个辅助参数和证明 $n$ 合成。
- **统一制证。** 外部可复用的核心是移位素数定理的量词。把限制施加到可选导子的前驱，才可直接挑出足够多的候选。把同一限制施加到输入素数的前驱只会给出子族。基线后续提交 `R0435` 已加强矩形检验，本文第 2 节独立用更保守的半边矩形和子集计数。
- **七个项目。** 本轮回看了七库清单的仓库入口及[上次源码笔记第 8 节](../RESEARCH-PRIME-BRIDGES.md)。[Left to Solve](https://github.com/lefttosolve2/open-math-agents) 的阶乘截断和 [P vs NP](https://github.com/open-goat/pequalnp-proofs) 的加权 Bézout 仍有参考价值。第 4 节的模数是已知的素数，阶乘位置也全都给定，不涉及对未知合数找最小因子。[Lean Eval](https://github.com/leanprover/lean-eval)、[Math-Challenge](https://github.com/lixiang90/math-challenge-millennium)、[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)、[Open Problems Lab](https://github.com/BrettKnox/open-problems-lab)、[Equational Theories](https://github.com/teorth/equational_theories) 的本轮入口检查未提供可直接代入双栈费用的定理。该检查不涵盖所有分支及 PR。

## 9. 有限核对与续查

新增 [`tools/race_jac_blocks.py`](../../tools/race_jac_blocks.py)。调用 `jacobi_blocks(p,r)` 时两个参数都须为已筛得素数，$r$ 奇且 $r\mid p-1$。它返回与 `race_jac.symbol(p,r,r)` 同方向的单位根和计数数组。`PeriodTrace` 要求 $h$ 奇且 $2h\mid r-1$。选择测试组时包含 $r\equiv1\bmod4$，以检查偶数半次数。测试中的慢速对照不计入候选算法。

- 独立云盘目录为 `${WORKDIR}`。输入依赖 `tools/race_jac.py`、`tools/race_sext.py` 来自本地 `133663146` 基线，使用已装的 python-flint 0.8.0。最终脚本 SHA-256 为 `8bfd370c9569a8c840650f6910db9356ce7e01401ff3a87ed1e15b2a4175b32a`。输入两端哈希一致。
- 对 199 以内的奇素导子，135 个符号矩阵的非零行列式与多项式结果式绝对值一致，含 54 个偶数半次数子域。另有 5,872 组投影保阶对照通过。209 组系数与逐项枚举完全一致。153 组范数、换基及长幂结果与全环对照一致，含 69 组偶数半次数。其间素数顶验 66 组、合数对照 87 组，另有 15 个合数参数组在换基提前拒绝。合数对照只要求两个算法得出相同结果，不要求孤立顶验拒绝全部合数。
- 另取 `race_split_test.period` 的 131 位正例，$r=271,h=3$。83 个辅助素数的系数、子域顶验、全环回代均一致。所取参数只用于该算例，未在该例重跑 Kummer 段或渐近选参器。没有运行全域性能基准。
- 完整日志 `logs/audit4.log`，最近验证清单 `checkpoints/verified4.sha256`，其 SHA-256 为 `原校验值已省略`。上次输入及日志可用 `checkpoints/saved3.sha256` 复核。
未改云端设置、未提交研究台，未向外部仓库发布。未做 Lean 验证、完整程序合并、冻结机器首次停机和时钟证明。

复核时先按云端指南确认挂载。下列命令仅在云端执行，重跑另存日志。

~~~sh
set -eu
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
# 请根据本地依赖设置 PYTHONPATH
sha256sum -c checkpoints/verified4.sha256
nice -n 16 python3 -Bu input/race_jac_blocks.py >"logs/recheck-$(date +%s).log" 2>&1
~~~
