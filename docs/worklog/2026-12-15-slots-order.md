# 第三十八轮　从可选素数的前驱到单个近三次制证算法

2026-12-15　L-prime-certificates-faster-uniform-bit-race　研究记录

## 1　结论和依赖

以 $b=\operatorname{bitlength}(n)$、$W=\lceil\lg(2b)\rceil$。沿用[第 37 轮](2026-12-15-bands-order.md)的快速位模型，允许按地址访问，寻址、位读写、临时空间清理都付费，$\widetilde O$ 隐去多对数。生成指对每个充分大素数含完整自验和全部失败的期望费用，独验指对所有充分大的输入、任意证书的确定性最坏费用。一次生成允许失败。未用 GRH，未分解 $n\pm1$。

|方案|费用上界|结论性质|
|---|---|---|
|第 37 轮两遍 BV|$b^{7/2+o(1)}$|独立于 011 的原纸笔基线|
|第 38 轮双区间|$b^{3.21+o(1)}$|以 011 的固定维供给为前提，不用快速矩阵和 KU|
|固定 $L$，$\eta=1/L$|$b^{3+11\eta/8+o(1)}$|以同一供给为前提，取 KU 的 $\delta=\eta/8$|
|单一公开选层器和统一复合算法|$b^{3+o(1)}$|以相同的逐固定维供给为前提，第 7、8 节给出对角化，无收敛速率假设|
|冻结双栈|未达标|上述快速位结果不能替代双栈步数|

**逻辑边界。** 以下把手稿中需要的结论记作 H。H 只进入新算法在每个充分大位长上有足量计划的证明。任何给定计划的合数可靠性都不需要 H。第 8 节的公开计数及条件费用也可在没有 H 时逐输入使用，无法据此无条件断言所选层数趋于无穷。本报告不宣称解决了 011 的独立审稿问题。

已复读[分档基线](2026-12-15-bands-order.md)、[逐档独立审阅](2026-12-15-graded-audit.md)、[分块阶乘](2026-12-15-jac-blocks.md)、[此前对 011 的判断](2026-12-14-openai-order.md)、[原程序](../../tools/race_bands.py)和[原 Lean](../../research/uniform/lean/RaceBands.lean)。原先 $Y$ 需压过 $bD_0^2$，小端 $3+\rho$ 和全宽范数 $4-\rho$ 给出 3.5 平衡点。这里允许真实阶很大却避开全部指定因子时也必须落在小余因子里。统计的对象始终是可挑选的 $r$。此前关于不能把输入前驱的平均结论用于每个输入的警告依然有效。

### 1.1　文献核查

[OpenAI 011 原目录](https://github.com/openai/math/tree/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026)，[定理 1.1 源码](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/build/sections/01-introduction.tex)。2026-12-15 查询 [main](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 及[该目录提交史](https://github.com/openai/math/commits/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026)，返回的目录提交为 2026-10-06 初始提交 R0442，稿件标日 2026-09-24。未发现该目录后续更正或撤回。检索 [ProofSearch 勘误库](https://github.com/ProofSearch/errata)、原仓库公开议题及公开审阅，未定位推翻该定理的勘误。这不保证没有勘误。[独立审阅第 011 项](https://github.com/kusasyu36/openai-math-audit)对第 3.1 定理可能给出的强分布推论提出保留，对第 4.1 命题的矩估计仅部分核查，未给出反例。[另一份逐条记录](https://erdosproblems.ai/wiki/library/arithmetic_functions/openai_2026_poisson_dirichlet_law_prime_predecessors)也区分了核对陈述与验证证明。

定理 1.1 以 $3\le r\le x$ 的素数等权，按重数降序列 $r-1$ 的素因子，不足补一。每个固定维数 $k$ 和有界连续函数，对前 $k$ 个 $\log\ell_i/\log(r-1)$ 的平均，以 $\pi(x)-1$ 为分母，当实数 $x\to\infty$ 收敛到均匀断棍长度降序排列的相应期望。未给本文所需的增长维一致速率。

核查了原文第 1、3、4、6、7、8 节的接口。第 3.1 定理单侧带标记 Type II 使用特定粗数、相位和对指定素数乘法不变的有界函数。依赖第 4 节带记忆的矩界和第 5 节主项。第 6 节双侧相关调用伴随稿 [Weighted dilation graphs](https://github.com/openai/math/tree/main/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026) 的定理 3.5、推论 3.11、引理 3.4、定理 4.1 和引理 4.3 等，另有第 9 节长素数多项式输入。第 7 节用这些估计抽出内域阶乘矩，第 8 节用按大小偏置的无放回抽样、未取质量和排序过渡到完整分布。没有复证这些解析估计，也没有把仅有光滑前驱的下界当作 H。

[Kedlaya–Umans 原文第 7 节](https://users.cms.caltech.edu/~umans/papers/KU08-final.pdf#page=25)的定理 7.1 和 7.7 对有限环给出位成本。第 6 节逐项核对输入形状和可逆性。第 7 节另给适合本题的显式变参证明，不靠固定 $\delta$ 定理中未列出的常数。

## 2　指定大因子与逐输入损失

**供给 H。** 固定 $k,y,\alpha,\beta$，$0<\alpha<\beta$，$k\beta<y$，且 $y-k\alpha<\alpha$。令 $Y=\lfloor b^y\rfloor$。要求至少 $cY/\log Y$ 个 $r\in[Y/2,Y]$ 素，$r-1$ 有 $k$ 个不同的素因子在 $[b^\alpha,b^\beta]$。$c>0$ 可依赖固定参数。本文只需列出的参数族。

**从 1.1 到 H。** 在 $(\alpha/y,\beta/y)$ 内选取 $k$ 个互异且严格降序的长度，和小于一，余长小于最后一段。后者由 $y-k\alpha<\alpha$ 保证。依次将每段长度除以当前剩余总长，得到严格介于零一的切割比例。取一小开盒保持上述严格关系，独立均匀切割落入的概率为正，尾段再排序也不会挤入前 $k$。取支撑在这个有严格间隔的降序区内、有正期望且介于零一的连续小帐篷函数。对 $Y$、$Y/2$ 的加权和相减，素数定理给正主项 $\asymp Y/\log Y$，误差 $o(Y/\log Y)$。这里先相减带素数个数的总和。区间内 $\log(r-1)=y\log b+O(1)$ 一致，内缩的固定余量吸收误差，严格分离还保证选中的是不同素因子。

**可削弱的依赖。** 直接取 [011 定理 7.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/build/sections/07-extraction.tex) 亦足够。在内缩的互不相交小区间中分别取一个素因子，最低指数正且上端指数和小于一，故可取固定的内域余量。令尺度 $x=Y$，平滑非负截断支撑于 $(1/2,1)$ 内且积分正。各素数倒数和由 Mertens 公式趋于正数，元组计数一致有界，故加权总量给出 H。只需该内域下界，不用第 8 节全分布。这两条论证共享解析依赖。

**删项。** 对任意 $b$ 位 $n$，反复出现的指定大因子按
$$
\sum_{\ell\ge b^\alpha}\lfloor(Y-1)/\ell^2\rfloor=O(Y/b^\alpha)
$$
估计，允许在右侧对所有整数求和。$2^{v_2(r-1)}>W^4$ 时必被超过 $W^4$ 的最小二幂整除，损失 $O(Y/W^4)$。写
$$r-1=M\ell_1\cdots\ell_k,\quad M\le M_*=\lfloor b^{y-k\alpha}\rfloor.$$
去掉 $r\mid n$。令 $e_r=\operatorname{ord}_r(n)$。若每个 $\ell_i\nmid e_r$，由 $e_r\mid r-1$ 及互素消去得 $e_r\mid M$，包括 $e_r$ 含高二部的情形。因此 $r\mid n^M-1$。所有上述整除输入或缺标签的不同素数都整除
$$n\prod_{j=1}^{M_*}(n^j-1).$$
位长至多 $b(1+M_*(M_*+1)/2)+1$。只用来计数，无需构造。若 $1+2(y-k\alpha)<y$，损失 $O(b M_*^2)=o(Y/\log Y)$，常数对输入一致。不能把此界用于任意小阶集合，只覆盖所选结构中不含任何指定标签的导子。

**选一个真实标签。** 对每个精确一次的 $\ell$ 验 $n^{(r-1)/\ell}\ne1\bmod r$。该条件等价于 $\ell\mid e_r$。取首个合格者，$u=v_2(r-1)$，
$$D=2^u\ell=2m,\quad h=(r-1)/D,\qquad d=\operatorname{ord}_{\pm,r}(n^h).$$
$h$ 奇且 $\ell\nmid h$。$e_r\mid2hd$，所以 $\ell\mid d$，且 $d\mid m$。验方从 $m$ 开始依次试除 $2,\ell$ 并重验正负幂，无须循环至 $d$。不主张保留其他标签。$D\le W^4 b^\beta$。

**辅助素数。** $X=Y^2W^{20}$，$P$ 下定。用 [Vaughan 的 BV 估计](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)，两端相减、模数到 $Y$、误差幂取 6，合计 $O(X/W^4)$。高次素数幂另付 $O(Y\sqrt X\log^2 X)=O(X/W^8)$。因 $P\le b+1$、$Y\ge b$，$P\log X=o(X/Y)$，故少于 $P$ 个 $p\equiv1\bmod r$ 的模数至多 $O(Y/W^4)$。这个界只要求 $b\le Y\le b^2$，与 $k,L$ 无关。按 $1+ir$ 在 $[X/2,X]$ 的列筛，略过筛素数 $r$，其余从不小于其平方的首个倍数开始。每个选项 $\widetilde O(\sqrt X+X/r+r+b+Pb)$，含 $p\nmid n$ 的检查，只取前 $P$ 个。不筛全 $X$。

## 3　两段共享顶验与完整拒合逻辑

小端沿用[基线第 2 节](2026-12-15-bands-order.md)。公开选最早的扩域次数 $k_0=b^{o(1)}$ 及平方自由 $e$，$4k_0^2bU\le e<4(k_0+1)k_0^2bU$，$\ell-1\mid k_0$ 对所有 $\ell\mid e$。这里 $k_0$ 与导子的标签数无关。先拒偶数、完全幂及小于 5 的研究入口，重做 $e\mid n^{k_0}-1$、几何和与扭转顶验。保留 $A=\lfloor(e-1)/(k_0U)\rfloor,B=\lfloor e/(A+1)\rfloor$，碰撞点数严格过 $e$ 且 $\binom{2e-1}{e-1}>2^{k_0UA+k_0bB}$。任一实际素因子 $q$ 上取证书多项式的任一不可约分量，几何和给精确 $e$ 阶，平移插值和不同整数幂的根数矛盾排除 $\lg q\le U$。不相信外报不可约性。用 $2k_0 b+2$ 位公平字模 $n^{2k_0}$，成功率至少 $3(1-n^{-k_0})/(8k_0(1+\omega(e)))$，含比较和失败的单次费用 $eb^{2+o(1)}$。

对余下最小素因子有 $x=\lg q<b/2$。所有指数下界上取整，上界下取整，分段边界共同上取整后按半开区间相接。最后截止 $\lceil b/2\rceil$。每段从自己的左端点 $J$ 开始逐次翻倍到右端点，每个内档右端截断，但上界仍可用 $2J$。每段只选一次 $r$，只算一组 $B_p$ 和顶验。逐档重做以下不等式，不能拿整段最小计数去比最大容量。

令 $K=\mathbb Q(\zeta_r)^H$，$H$ 为阶 $h$ 的子群，$\tau$ 为复共轭。每个筛得的 $p$ 在全域分裂，标准 Jacobi 和 $J_p$ 用[分块阶乘和逆变换](2026-12-15-jac-blocks.md)恢复，保留零频 $p-2$。连续共轭倍增给 $B_p=N_{E/K}J_p$，$B_p\bar B_p=p^h$，验 $B_p^n=\sigma_n B_p\bmod n$。以下重述[基线第 4 节](2026-12-15-bands-order.md)在本参数上的关键条件。

1. 模 $q$ 有 $q\nmid rp$。在范数一且满足顶验的群中 $z^q=\sigma_q z$，故 $z^{n/q}=\sigma_{n/q}z$。取 $q,n/q$ 在伽罗瓦群模共轭后生成的**实际阶** $A_q$，$d\mid A_q\mid m$，有 $m/A_q$ 个轨道。取边长下整 $\sqrt{A_q b/x},\sqrt{A_q x/b}$ 的含端点网格，点数超过 $A_q$。同方向或反方向碰撞给两个不同整数幂，因 $n$ 非完全幂，$q,n/q$ 乘法独立。每个初读的根数至多 $2^{1+2\sqrt{A_qxb}}$。此时才用 $A_q\ge d$，得总对数上界
$$L_J=m/d+\left\lceil2m\sqrt{2Jb/d}\right\rceil.$$
2. $B_p/\bar B_p$ 的理想赋值在每对相反陪集上以 $\sum_{a\in C}\operatorname{sgn}(r-2a)$ 给出。相反陪集反号，矩阵按带符号置换求和。用全部奇特征，特征值为 $(\chi(2)^{-1}-2)B_{1,\chi}$ 或逆特征对应值。因素导子本原奇特征非消失，行列式绝对值在 $[1,r^m]$，Smith 变换给几何核同一上界。$m$ 偶时不能把符号回绕改成普通循环。周期整基的判别式上界和 Minkowski 代表给普通类数 $\le r^{4D}$。
3. 每对共轭素理想选择一侧，共 $mP$ 个支撑，允许重复取 $s_J$ 个。按普通类分组，类内以固定基准取主化元与其共轭之比。施加上述共同作用后与相应标准和之比的共轭积相差单位根，$n$ 奇使单位根也满足顶验。若两个读数模 $q$ 相同而商 $z\ne1$，则 $(z-1)\bar W_i W_j$ 是非零整理想且包含于 $(q)$，给 $q^{2m}\le2^{2m}X^{2s_J}$。$z=1$ 时支撑不交给同一理想。
4. 取 $\lambda=\operatorname{bitlength}(X)$，$s_J=\min(mP,\lfloor mJ/(2\lambda)\rfloor)$。$J>2$ 给 $m+s_J\lambda<mJ$，故单射。验 $2\le s_J\le mP$ 和
$$s_J-1>(4D+m)\operatorname{bitlength}(r)+L_J.$$
这与 $\binom{mP+s_J-1}{s_J}\ge2^{s_J-1}$ 及以上三个损失矛盾。采用 [RaceBands.contradict](../../research/uniform/lean/RaceBands.lean) 的整数组合门。无需外报 $q$ 或计算理想类。

**统一余量引理。** 段的左右指数为 $s,t$，$d\ge b^\alpha,P\ge b^\pi$。只要
$$s+\alpha>1,\qquad 2\pi>t+1-\alpha,$$
则两个候选 $J/(2\lambda)$、$P$ 除以 $\sqrt{Jb/d}$ 分别至少为常数乘 $b^{(s+\alpha-1)/2}/W$ 和 $b^{\pi-(t+1-\alpha)/2}$。前者在左端最紧，后者在右端最紧。这两个比值趋于无穷，且两候选都压过 $O(W)$，吸收 $9\operatorname{bitlength}(r)$、$1/d$ 和全部取整。此结论先固定参数；变参时须实际检查。

## 4　双区间 3.21 的账本

按题设 $U=\lceil b^{.21}\rceil$，每段 $Y=\lfloor b^y\rfloor$，$P=\lceil b^\pi\rceil$。

|段|$s,t$|$k,y$|$\alpha,\beta$|$\pi$|$y-k\alpha$|$1+2(y-k\alpha)$|
|---|---|---|---|---:|---:|---:|
|一|.21，.61|2，1.60|.795，.799|.41|.010|1.020|
|二|.61，1|3，1.20|.395，.399|.81|.015|1.030|

$k\beta$ 分别为 1.598、1.197，严格小于 $y$。两段均有 $s+\alpha-1=.005$，$2\pi-t-1+\alpha=.005$，所以两边的幂余量都是 .0025。$D\lg(2r)=o(b)$。取整保护在两段均重算。

|单段步骤|第一段指数|第二段指数|
|---|---:|---:|
|限次抽样、试除、阶、等差筛、验 $p\nmid n$|1.60|1.81|
|所有标准和 $P(\sqrt X+r+X/r)$|2.01|2.01|
|共轭范数 $Prb$|3.01|3.01|
|普通整数周期列 $rD^2$|3.198|1.998|
|Newton、导数逆 $D^2b$|2.598|1.798|
|迹换基及回代 $PD^2b$|3.008|2.608|
|子域长幂 $PDb^2$|3.209|3.209|

表均另加 $o(1)$。直接以非负整数循环卷积递推 $\theta^i$，$\theta=\sum_{a\in H}\zeta_r^a$。第 $i$ 列系数和 $h^i$，每项 $O(1+i\log r)$ 位，按实际位长算到 $D$，故为 $\widetilde O(rD^2)$。取各陪集系数减常数后才用模 $n$ 全宽列。若每步都按 $b$ 位计，第一段 $rDb$ 会到 3.399。原 PeriodTrace 的生成元穷举另付 $\widetilde O(r^2)$，最高 3.20，亦在预算内，可改为按 $h$ 的素因子检验。此路线无需快速矩阵。小端最高 $3+.21=3.21$。

## 5　固定精度的近三次族

固定 $L\ge2$，$\eta=1/L$，再让 $b$ 趋于无穷。取 $U=\lceil b^\eta\rceil$。对 $i=1,\dots,L-1$，写 $j=L-i$，
$$s=i/L,\quad t=s+\eta,\quad a=j/L,\quad k=\lfloor L/j\rfloor+1,\quad
y=ka+\eta/8,\quad\pi=t,$$
$$\alpha=a+\eta/(16k),\qquad\beta=a+3\eta/(32k).$$
关键在 $L+1\le kj\le L+j$，包括恰好整除时。于是
$$1+9\eta/8\le y\le1+a+\eta/8\le2-7\eta/8,\qquad
y-k\alpha=\eta/16,\quad y-k\beta=\eta/32.$$
每个固定参数都满足 H 的开集条件。余因子至多 $b^{\eta/16}$，删除指数 $1+\eta/8$，比供给低至少 $\eta$。$u$ 的门给
$$b^{a+\eta/(16k)}\le d\le D\le W^4 b^{a+3\eta/(32k)}.$$
$\beta<1$，故 $D\lg(2r)=o(b)$。令 $\gamma=\eta/(16k)$，两项余量分别为 $\gamma$ 和 $\eta+\gamma$。所有固定的 $L-1$ 段最终都通过。

用第 6 节的投影和复合，$\delta=\eta/8$，每段费用指数如下。

* 前段 $3+\eta$。全宽范数 $1+\pi+y\le3+9\eta/8$，恢复少一，等差筛与检查不超过 $2+o(1)$。
* 主幂 $2+\pi+\beta=3+\eta+3\eta/(32k)$。普通 $PD^2b$ 为 $1+\pi+2\beta\le 3+3\eta/(16k)$，用了 $s\ge\eta$。平方项不产生更大费用。
* 转换 $Pr^{1+\delta}b^{1+o(1)}$，指数 $1+\pi+y+\delta y\le3+11\eta/8$。单位网格只须每段一次，已覆盖。

因此给定 $\varepsilon>0$ 固定取 $L>11/(8\varepsilon)$ 即可吸收 $o(1)$ 得 $O_\varepsilon(b^{3+\varepsilon})$。这里的常数和起点都允许依赖 $L$。用第 7 节显式算法还可把固定族的总上界收紧为 $3+9\eta/8+o(1)$。

## 6　有限环的幂投影及精确回代

### 6.1　KU 的假设

[Kedlaya–Umans 定理 7.1、7.7](https://users.cms.caltech.edu/~umans/papers/KU08-final.pdf#page=25)允许有限环 $(\mathbb Z/c\mathbb Z)[Z]/E(Z)$，$E$ 首一。取 $c=n,E=Z$，环大小 $n$，用 $d_c=r-1$ 避免与正负商阶混淆。模多项式 $\Phi_r$ 首一。7.1 取变量数一、$N=d_c$，需要 $Nd_c^\delta$ 个两两差为单位的元素，时间 $(d_c+N)^{1+\delta}\log^{1+o(1)}n$。7.7 在 $d_c^{1+\delta}$ 个这样的点上给 $d_c^{1+\delta}\log^{1+o(1)}n$ 的模幂投影。两者是固定正 $\delta$、充分大次数的结果。第 7.5 定理有小特征有限域假设，不在此使用。7.7 的证明另行处理非代数多模归约的转置，不能把任意位程序直接转置。

取 $N_0=\lceil d_c^{1+\delta}\rceil$，检查 $N_0\le n$，逐一算 $\gcd(j,n)=1$ 对 $1\le j<N_0$，即保证 $0,\ldots,N_0-1$ 的差全为单位。费用 $\widetilde O(N_0 b)$。素数端 $n$ 指数大，最终自动过。非单位直接拒，不能在未知合数上默认插值成立。第 7 节的定制算法按实际插值点数检查。

### 6.2　泛函和缺一项边界

设 $E_r=\mathbb Q(\zeta_r)$，循环数组 $v=\sum_{j=0}^{r-1}v_j\zeta_r^j$，$\gcd(h,n)=1$。取
$$\tau_v(f)=h^{-1}\operatorname{Tr}_{E_r/\mathbb Q}(vf)\pmod n,\qquad
\tau_v(T^i)=(r v_{-i\bmod r}-\sum_jv_j)/h.$$
因为全域迹在零指数为 $r-1$，其余为 $-1$。给全部坐标加同一个常数时两项抵消，故在模 $\Phi_r$ 的环上良定。对 $v=1,B_p,\sigma_n B_p$ 及 $f=\theta^i$，乘积在子域内，正是子域迹。将 $i=0,\ldots,r-2$ 的泛函向量送入幂投影，得到对应的 $\tau_v(\theta^i)$。

**一次容易漏掉的截断。** 通常输出只有 $r-1$ 个值。若 $h>1$，$D\le r-2$。若 $h=1$，$D=r-1,\theta=\zeta_r$，Newton 最后还要 $\operatorname{Tr}(\zeta_r^{r-1})=-1$，单独填入。其余两个 $v$ 只要前 $D$ 个值。

### 6.3　换基的验方契约

用 $v=1$ 的迹和 Newton 恒等式重建首一周期多项式 $f$，所有 $1,\ldots,D$ 的逆先查单位。检查 $f(\theta)=0\bmod\Phi_r$，以多项式扩展欧几里得算 $f'$ 的逆，每轮非零除式首项都要可逆，结果逐项验。对两个剩余 $v$，记 $s_j=\tau_v(\theta^j)$。取
$$g_v=\left[f(X)\sum_{j=0}^{D-1}s_j X^{-j-1}\right]_{\ge0},\qquad C_v=g_v(f')^{-1}\bmod f.$$
在互异根上 $g_v$ 取对应嵌入值乘 $f'$，见[先前迹配对推导](2026-12-15-jac-blocks.md)。对每个 $C_v$ 独立复合查 $C_v(\theta)=v\bmod\Phi_r$，再查 $C_B^n=C_{\sigma_n B}\bmod f$。若 $D=d_c$，不能直接截掉 $f$ 的首项。这里 $h=1$，直接验 $f=\Phi_r$ 且 $\theta=T$，或把 $f$ 的首项单独求幂后加回。其他 $D<d_c$ 可直接补零。

素数端两不同周期之差为非零代数整数，绝对范数 $\le(2h)^D$，实际查 $D\operatorname{bitlength}(2r)<b$，故各几何点取值互异。商中 $f'$ 可逆。合数端即使 $f$ 不是最小多项式，精确消去与两次全坐标回代仍保证顶验推出真实等式，不能只随机抽几个坐标。原域循环数组商到 $\mathcal O_{E_r}/n$，子域整基由陪集和给出，系数复制嵌入在任意模数仍单射。因此单位失败、异常除法和错误回代安全拒绝。

## 7　统一的快速复合及转置，不要求随精度变化的黑箱

仅知道每个固定 $\delta$ 都存在程序，不足以把 $\delta$ 换成随输入变化的数。以下在 $b\le Y\le b^2$、$R=r-1=\Theta(Y)$ 的本题范围，直接按 KU 第 3、4、7 节的数字拆分和多模思路给同一份确定算法。所有估计均对这个范围一致。目标每次 $Rb^{1+o(1)}$，即含位长因子 $b$，不另付完整周期矩阵。

**数字拆分。** 令 $u=2^{\lceil\sqrt{\operatorname{bitlength}(R)}\rceil}$，$c$ 为 $u^c\ge R$ 的最小正整数，$A=u^c<Ru$，$c=O(\sqrt W)$。将外多项式系数补至 $A$，把下标写成 $c$ 位基 $u$ 数字，得到各变量次数小于 $u$ 的多元多项式 $F$。算
$$g_j(T)=\theta^{u^j}\bmod\Phi_r,\quad 0\le j<c,\qquad
N=1+(R-1)c(u-1).$$
连续平方共 $O(W)$ 步。$F(g_0,\ldots,g_{c-1})$ 作为未约化一元多项式次数小于 $N$，约化后就是所求复合。验 $0,\ldots,N-1$ 的差为单位。在这些整数点 $\beta_i$ 快速求全部 $g_j(\beta_i)$，得到 $N$ 个元组。对元组求 $F$ 值，再单变量插值、模 $\Phi_r$。$N,A\le Rb^{o(1)}$，门、预处理、插值、单变量约化均为 $Rb^{1+o(1)}$ 以内。

**单变量转置。** 给泛函 $\lambda$。最后的循环约化的转置直接用 $\lambda(T^i)$，先以 $i\bmod r$ 周期延拓，其中第 $r-1$ 项为前 $r-1$ 项之和的负数。设 $S(X)=\prod_i(X-\beta_i)=\sum S_jX^j$，插值转置给第 $i$ 点权重
$$
\frac{1}{S'(\beta_i)}
\sum_{t=0}^{N-1}\beta_i^t
\sum_{j=0}^{N-1-t}\lambda(T^j)S_{j+1+t}.
$$
这是 $\lambda$ 作用于 Lagrange 基，内和一次反向卷积，外和一次多点求值，单位分母已验。多元求值转置后逆置换并丢掉补零部分，即 $\lambda(\theta^j)$。这里转置的是具体线性映射。

**多元一步的正反两向。** 核矩阵元素为 $\prod_{\nu<c}x_{i,\nu}^{e_\nu}$，$0\le e_\nu<u$。正向按 $A$ 项求和，转置按 $N$ 项求和。任一方向在模 $m$ 上取每个输入和点的非负标准代表，新输出在整数中均小于
$$
2^{H(m)},\qquad
H(m)=2+\operatorname{bitlength}(A+N)+(1+c(u-1))\operatorname{bitlength}(m).
$$
因此选择若干不同素数使乘积超过 $2^{H(m)}$，各自重算相同的和，CRT 精确恢复非负整数，再模 $m$。即使某素数整除 $m$ 也没有除 $m$ 的步骤。两层中每次都用本层标准代表重新估计。小模数上点可以重合，求值允许重合，转置按点把权重相加，不能把转置变成在这些模数上插值。

第一层 $m=n$，$H_1=b^{1+o(1)}$。按升序筛素，至首次乘积过线，素数最大 $O(H_1)$，总对数长 $O(H_1)$，由素数定理或 Chebyshev 界保证，可倍增筛界，实际检查整数乘积。用乘积树、余数树一次拆分每个系数和点，反程用同树的快速 CRT，逐层预存左右互逆，合并费用按该层模数总位长计。每个标量全树 $\widetilde O(H_1)$。逐素数从头再读一遍所有全宽数会多付一个 $b$ 因子。

第二层对每个第一层素数 $p$，$H(p)=O(Wcu)$，末层素数 $\ell\le O(Wcu)$，每个父节点仅 $b^{o(1)}$ 个。末层将点散布到完整网格 $\mathbb F_\ell^c$。以 $K=\max(u,\ell)$ 计，
$$
K^c\le u^c(O(Wc))^c\le R\,2^{O(\sqrt W\log W)}=Rb^{o(1)}.
$$
沿每个坐标方向分别做长度 $u$ 到 $\ell$ 的一元求值，或逆序做其转置。每条线准线性，求值可用首一积树。转置求 $\sum_x w_x x^j$ 用 $\sum_x w_x/(1-xT)$ 的前 $u$ 项，二分合并分子分母后做常数项一的幂级数逆，含 $x=0$。每轴至多 $K^{c-1}$ 条线，另计散布、聚合、排序与复制 $O((N+A)c)$ 个小字。每末层工作 $Rb^{o(1)}$。两级小模数个数及全部大数搬运合计 $Rb^{1+o(1)}$。循环、位宽和网格大小都由输入算出，无无限精度常数表。正反两向都通过有界整数和重构，未把非线性取模的程序逐指令反转。

## 8　单个算法的对角化

**反面检查。** 直接取 $L=\lfloor\sqrt W\rfloor$ 并代入 H 没有依据。给定每固定层的极限也不能据此断言该层的密度常数沿对角线下界为 $W^{-2}$。任意外报 $L$ 还可能让错误证书触发低层昂贵路径。

**公开预选。** 在读取证书前，由 $n$ 惟一确定 $L_*(n)$。从 $\lfloor\sqrt W\rfloor$ 降至 2。对每个候选 $L$ 用第 5 节的全部段和第 3 节内档，先验非空、端点相接、$M_*\ge2$、$n>X$。可加预筛，用 $r=Y,m=d=\lceil b^\alpha\rceil$ 检查数值门；它只是必要流程中的额外拒绝，实际选中者仍重验。第 3 节余量引理保证每个固定 $L$ 最终通过此预筛。

每段枚举 $[Y/2,Y]$ 中的奇数。只统计通过以下条件的不同 $r$。

* 试除证素，分解 $r-1$，选最小的合格 $k$ 个标签，查精确重数、余因子和二部，检查 $n\bmod r$。
* 按序找一个实际标签，算 $h,m,d$，查 $D\operatorname{bitlength}(2r)<b$ 及全部内档的实际整数门。
* 计数到 $\lceil Y/W^2\rceil$ 就可停止该段。**这时不筛任何 $p$，不做大环计算，不验候选的长幂。** 全段都够才接受这个 $L$。若全部层都失败就返回失败，完备性只讨论充分大素数。也可在公开无层时改接第 37 轮保底，主程序没有启用保底。

**为什么在预算内。** 对每个 $L$ 有 $Y\le b^2$。一个 $r$ 只花 $\widetilde O(\sqrt Y+b)$，分解后阶按 $2,\ell$ 两种素因子剥除；内档门只用多对数位整数。枚举代价
$$
\widetilde O(Y^{3/2}+bY)\le b^{3+o(1)}.
$$
不能对每个候选用 $O(r)$ 顺序算阶。全部层的段数为 $O(W)$，所有有理幂的分母 $O(L^2)$，整数根比较所用字长也只多对数。无论 $L$ 最终取何值，预选成本一致。

**为什么层数一致趋于无穷。** 固定任意 $L_0\ge2$。H 及第 2、3、5 节对这个固定的有限段族给出各段至少 $c_{L_0}Y/W$ 个通过预选的 $r$，删项上界对所有 $b$ 位 $n$ 一致。最终超过 $Y/W^2$，且 $L_0$ 已进入搜索范围。因此对每个充分大位长上进入预选的全部 $n$ 都有 $L_*(n)\ge L_0$。这里从不推断实际增长维数满足 PD 极限。仅以固定层证明有一个候选可用，较大的层由验方真的数过。所得 $\eta_*=1/L_*(n)=o(1)$ 对任意恶意证书一致。

**剩余供应与重试。** 预选后仅对确定的层使用第二遍 BV。第 2 节坏模数 $O(Y/W^4)$ 与层无关，因此每段至少 $Y/(2W^2)$ 个可提供 $P$ 个辅助素数。素数端 $n>X$，其余单位门及周期非退化都由尺寸保证。每段每次用 $\operatorname{bitlength}(Y)$ 位独立公平字，范围外记失败，每字成功质量至少 $1/(4W^2)$。每段至多 $W^4$ 字，联合漏失 $\le O(\sqrt W)\exp(-W^2/4)=o(1)$。固定双区间或固定 $L$ 可省公开枚举，直接用固定的正密度得到同样的最终保证。

**一致费用。** $D\le W^4 b^\beta$，$P\le2b^\pi$，$r\le b^y$ 对所选层是直接检查的上界。第 7 节只需显式 $N$ 个点，$N\le b^{2+o(1)}$，充分大素数端总可用。$1+\pi+y\le3+9\eta_*/8$，$2+\pi+\beta\le3+\eta_*+3\eta_*/(32k)$。前段 $U=b^{o(1)}$，搜索 $k_0$ 的小素数乘积目标仍统一取 $b^3$，故 $e=b^{1+o(1)}$。各步多对数和第 7 节的显式 $2^{O(\sqrt W\log W)}$ 可一致吸收，合计 $b^{3+o(1)}$。

**证书和所有出口。** 证书是 $2k_0$ 个各 $b$ 位的前段系数，以及每段一个各 $\operatorname{bitlength}(Y)$ 位的 $r$，总长 $2k_0b+O(W^{3/2})$。验方自行确定模式、计划和长度，流式读满再查尾一位。缺位、超界、系数超模、任一条件失败都拒绝。不能用证书切换到 3.21 或任一低层。生成方先做同一预选，依有界独立字逐段选 $r$，再完整调用验方，成功才写证。预选、生成中的每次筛选、验方冷重建、最后一个 $p$ 的最后一位失败、位读写、按实际工作区清零都计全额。一次有界尝试可只给失败，素数上用单次最坏费用除以 $b^{-o(1)}$ 的成功质量即得期望界。没有对合数作无限重试承诺。

**尚未解决。** 快速位模型下的近三次不含冻结双栈程序。按一般顺序扫描模拟随机访问，时间平方损失可至 $b^{6+o(1)}$，且尚未构造冻结代码。即便忽略搬运，当前单次前段账本仍为近三次。以上不推出任何普遍二次下界。

## 9　实验、形式化和重放

源码提交 `R0443`。依赖第 37 轮 `R0434`、分块版 `R0436` 与第 36 轮矩形修订。文件如下。

* [race_slots.py](../../tools/race_slots.py) 有双区间、公开预选、固定层窗口、生成尝试及独验。调用方公开固定 pair 模式。有限参考路径 TracePeriod 逐次求幂投影，以 FLINT 复合回代。它没有宣称解释器和所链接多项式库实现渐近复杂度。
* [race_digit_trace.py](../../tools/race_digit_trace.py) 在小规模下用两层 CRT 验证数字拆分、复合、模幂投影、内积对偶。小样例显式 Lagrange 列、直接网格和逐素数合并只核对恒等式。渐近版要使用第 7 节的快速树与逐轴算法。本次没有在渐近尺寸部署该后端。
* [race_slots_test.py](../../tools/race_slots_test.py) 含带证素数、参数和负例。只在生成各自检查范围内的整数，不创建天文位长输入。
* [RaceSlots.lean](../../research/uniform/lean/RaceSlots.lean) 在 Lean 4.36.0 严格编译及 leanchecker 独立重放通过。9 项声明的公理输出只含 propext、Classical.choice、Quot.sound 的子集。missing、deletion 证明缺标签整除余因子和给定幂同余下的删项，detect、signed 证明真实标签及投影整除，excess、exponent 核对整数商与 $y$ 预算，capped、traceShift、twoBlocks 证明截断、迹代表不变性及双区间局部算术。未形式化 PD、BV、数域计数、完整 CRT 程序和机器计时。

### 9.1　实际覆盖范围

1. **真实素导子与虚拟输入分开。** 名义 $b=2^{160}$，两段分别找到 256 位、192 位真实素导子，$M=2$。先构造 $\ell=1+k2^t$，$2^{2t}>\ell$，用半幂为负一验素。再构造 $r=1+2\prod\ell_i$，对 $r-1$ 的完整已知分解，验底 2 的满幂和全部降阶差互素，强制每个素因子对应阶含 $r-1$，故 $r$ 素。用 $2^{b-1}+1$ 模 $r$ 的值检查投影阶。两段都过形状和投影，都未过完整计数门。大数和见证仅保留在云端日志。
2. **参数算术。** 对 $b=2^{160},2^{512},2^{8192}$，双区间保守门依次过 0、0、2 段。$b=2^{4096}$ 时 $L=4,8$ 的保守门分别过 0/3、0/7。另在 $(\lg b,L)=(16384,4),(65536,8)$ 全段核对分项充分条件 $J_{\min}d_0>128\lambda^2 b$、$P^2 d_0>32 J_{\rm stop}b$、$\min(P,\lfloor J_{\min}/(2\lambda)\rfloor)>2(9\operatorname{bitlength}(Y)+4)$，其中 $d_0=\lceil b^\alpha\rceil$。前两式分别让两截断项超过根号量两倍，第三式覆盖固定损失。未枚举这些位长的全部导子，未做相应的全域制证，不可从参数表认定有效起点。
3. **逐项差分。** 小素导子上保阶 154336 组，缺全部标签 878 组，含偶半次 64800 组、三标签及以上 33080 组。重复因子和二部越界单独拒绝。迹与原换基、全环幂一致，素数 100 组、合数 99 组，含 $h=1$ 补末迹 80 组及偶半次 79 组，另 1 组非单位提前拒绝。篡改导数逆、传入非子域元都在回代被拒。两层 CRT 正反向在 101、10201、10403、35 上合计 7 组，含重素因子和两个不同素因子。
4. **历史负对照。** 对 15、77、125、143、899、1105、5459、294409、118901521，两模式小输入均拒，并逐个验连续网格的首个非单位差 3、7、5、11、29、5、53、37、271。不能据小输入的计划失败声称每项都走完整条长幂。重跑旧 evil，包括 899 的方向不相交、143 的半式、1105 的伪字段、294409 模 9 的 68 次裸验误收和 2204 个合数对照。保留 $118901521=271\cdot541\cdot811$ 在 $r=23,h=11$ 的 65 次裸顶验全部误收，真子域投影阶一。第 37 轮原测试重放通过，131 位正例依然只属旧有限参数。

### 9.2　续算记录

云端独立盘目录 `${WORKDIR}`。本地核对源码哈希与云端副本一致。上轮 21 项清单恢复通过。新 `checkpoints/final.sha256` 有 29 项，清单本身 SHA-256 为 `原校验值已省略`。初次位长试算的朴素二分根过慢，停掉本轮该探针后改用 FLINT 整数根并重跑。python-flint 0.8.0，所有项目计算、编译物和完整日志均在云端。

在同一已备好数据盘的环境中复核如下。

```bash
set -e
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
export LEAN_NUM_THREADS=1 PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH
cd verify
sha256sum --quiet -c ../checkpoints/final.sha256
nice -n 15 python3 -Bu race_slots_test.py
nice -n 15 python3 -Bu race_digit_trace.py
nice -n 15 python3 -Bu ../../race-bands-1215/verify/race_bands_test.py
nice -n 15 python3 -Bu ../../race-split-1215/verify/race_split_test.py evil
nice -n 14 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/RaceSlots.olean RaceSlots.lean
nice -n 15 leanchecker -v RaceSlots
```

后续最有价值的独立检查是直接证明第 2 节 H 的稀释版本，或独立审阅 011 的内域下界。公开计数门只需要每个固定层最终每段过 $Y/W^2$，并不需要完整的随机分拆极限定理。
