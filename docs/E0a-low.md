# E0a · 低重数支撑、复乘临界点的整数下降

2026-12-15，L-prime-certificates-faster-uniform-bit-race。接 [CM](E0a-cm.md) 和 [成本](E0a-cm-cost.md)。第 1–3 节依赖预印本，第 4–7 节不依赖 Family 385。新判据属于指定输入族。没有证明该族有无限多个素数，也没有取得冻结机时限。

## 1　换测量项

用 [Family 385 目录](https://github.com/openai/math/blob/main/history.md#december-14-2026)、[第一篇 TeX](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex) 的标签定位。[官方形式化说明](https://github.com/openai/math/blob/main/lean/docs/385.md) 不为以下推论提供内核证明。采用原稿的谱高度比较、修正项及局部引理，以下是独立代入和扩展，未复证整套谱高度理论。

$t\ge1$，$H=3t^2,M=H^2,N=M^2-M+1$，$O=\mathbb Z[\omega]$，$\omega^2+\omega+1=0$。写 $\lambda=1-\omega,\ \alpha=\lambda t$，则 $\lambda^2=-3\omega$，
$$A=\pi=1+\alpha^4,\qquad B=\alpha^4=M\omega^2,\qquad C=1.$$
相差一，三项两两互素。$\pi\bar\pi=N$，$(N,6H)=1$。若有共同素理想，它整除 $M(\omega^2-\omega)$，不可能。故每个 $q\mid N$ 分裂（惰性理想不变，3 分歧），恰一侧整除 $\pi$，范数为 q，指数恰为 $m=v_q(N)$。在原稿的高度平均中这一侧权重为 $1/2$，取更大分裂域后此侧所有延拓的权重总和不变。

若 N 的正重数全至少四，B 亦然，单位无正重数。由第一篇 thm:eisenstein 最大模小于 $2^{55}$，故 $N<2^{110}$。这是旧结论。新方向用 eq:master 在 X 允许任意本原 Eisenstein 和，测量非最大项 A。高度为 $\log M$，三个归一化模为 $\sqrt N/M,1,1/M$。用自然对数，$G=.10009,\ \gamma_v=G\,\mathrm v(A)$。

* $p>3$，A 的 $m\ge3$ 用 F4good 的 $k=3$，$T_X>G$，平均收益至少 $mG$。未测 B 正重数至少四，F4good 未测行的证明中四次根深度至少一，不损失。全是单位同样无损。
* 在 2，A 是单位，B 赋值 $4v_2(t)$，不出现三。Xtwo 损失至多 $1/6$。在 3，B 的 $\lambda$ 阶 $4+4v_3(t)$，归一化赋值至少二，Xthree 损失至多 $7/18$。两处原目标 $G(4)\mathrm v(A)$ 和本目标都是零。
* $q>3,\ m=1,2$，不能直接套用 F4good 的高阶行。以 T 记手稿的四次参数。$T^4-1=-A/C$，四个根分别离 $\pm1,\pm i$ 深度 m，各带三个立方根。加入所需单位根不分歧，后继二三幂开根只温分歧。前两组 $U^3=i(1+T)/(1-T)$ 或其逆的立方深度 m，故整图参数深度 $m/3$。Fcoefficient 和单位行列式换图给一阶系数下界 $m/3-1$。F4off 零权给每点 $-(1-m/3)/2$，乘半纤维得 $-(3-m)/12$。后两组分母为单位，取立方根保持接触深度，短长旗各占四分之一，$c=m,d=m-1$。一次时零权非负。二次时 $I_2(x)=\min(x,d,2c-x)$，从 $(1,1)$ 到 $(2,1)$ 逐点不减，旗标费不变。故 weightcheck 的末行确可沿用，收益至少 $(.30977+.15530)/4-1/12>0$。对两种 m，**每个 q** 损失至多 $G+1/6$，不再乘 m。

## 2　定量支撑

记 $R_2=\prod_{1\le v_q(N)\le2}q$。把左右同乘二，并将高度换为 $\log\sqrt N$，得到
$$(G-1/12)\log N<2C_*+(G+1/6)\log R_2,$$
$$C_*=R_X^*+(1/4+7/18)\log3-.31891+\log2/6+\log(M/\sqrt N)/12.$$
当 $N\ge2^{144}$，$M>2^{72}$。由 F3Jensen，$R_X^*\le\log Z_Q((1+1/M)^{1/3})/2$，$Q=2(1+1/\sqrt M)$。取 $z=2.001$，$z^3>3(1+2^{-72})z+2(1+2^{-36})$，故 $Z_Q<z$。末项不超过 $1/(24(M-1))$。有理上界给 $C_*<.845330<.8454$。用较松的 .8454 也有
$$146(\log 2)(G-1/12)>1.6908,\quad
(G-1/12)/(G+1/6)>.0628,\quad 1.6908/(G+1/6)<6.34.$$
因而 $N\ge2^{146}$ 时存在重数一或二的素因子，且全范围
$$R_2>\exp(-6.34)N^{.0628}.$$
小于 $2^{144}$ 时右侧小于一。脚本 [lo_exact](../tools/e0a/lo_exact.py) 用 $r=(x-1)/(x+1)$ 的奇次对数级数 48 项及正尾界验证。只证明支撑乘积，不能推出某一个 q 有这一规模。

## 3　单重数的障碍，含可变频率窗

以下是给定局部估值法的界，**不限制真实谱增益**。固定 X、原六旗和度量，仅用上节温分歧下界与孤立读数，未标半纤维取零权，旗标权跨频率固定。

原 $[1,4)$ 双层，二重处 $c=2,d=1$。记 $S_0=\frac12\log(2/\sqrt3), S_1=S_0+\frac12\log3$。gainX 的最优短权 $w_0=\sqrt{3e^{-S_0}/4}$，长权 $w_1=e^{-S_1}$，分别两折点内置、第二折点截到 4。积分为凹函数，导数为零给全局最优。总收益上确界
$$g_2=(2w_0-1+w_1-1/4)/6-1/12\in(.07633,.07639).$$
连续权可用有理数逼近。差距超过 .09027。令 $V=\sum_{v_q(N)=2}\log q$，$P_1=\prod_{q\parallel N}q$，于是
$$(G-1/12)\log N<1.6908+(G+1/6)\log P_1+(2G-.0763)V$$
在大输入成立。特别当 $V\le.1\log N$ 时，$(G+1/6)\log P_1>.00436\log N-1.6908$。这是条件性单重结果。

**不能靠换一二层窗口跨过 $1/6$。** 窗口固定、有界且远离零，充分大 q 时槽不交叠。甚至放宽成任意一层区和双层区。比较每单位质量的收益与二重门槛 $2/12$。双层每频短长各至多一，扣去另一半 $1/6$，总计至多 $1/3$，正好为两份门槛。因此要严格超过，删去双层区、保持原旗标费后，单层区还须有严格盈余。记 $I_1(x)=\min(x/2,2-x/2)$，单层未扣固定费的盈余密度是
$$\tfrac14(I_1(w_0z)+I_1(w_1z))-1/6.$$
其正部支撑是一个区间（凹性）。只保留这个区间可增加总盈余，若空已矛盾。按齐次性缩放为 $[1,Z]$，权相应乘原左端，积分与费用同比缩放。每个标的 $\int I_1(wz)\,dz/z^2-Sw$ 的最大值为 $2(e^{-S}/\sqrt Z-1/Z)_+$，由折点 $2/w$ 分段求导，若 $S\ge\frac12\log Z$ 则取零。两旗均活动时，以 $u=\sqrt Z$，归一化总收益为
$$\frac{A u-2}{2(u^2-1)},\qquad A=e^{-S_0}+e^{-S_1}<1.468.$$
严格小于 .1605，最大值约 .16039550（$u=(2+\sqrt{4-A^2})/A$）。仅一旗活动时单点 $I_1\le1$，更精确地 $(e^{-S_0}u-1)/(2(u^2-1))$ 的无约束最大值低于 .16（由 $e^{-2S_0}=\sqrt3/2<4\cdot.32\cdot.68$ 得严格小于 .16）。故即使换窗也没有正余量。双层单独不能取等，正权必有费用。混合窗的 .1605 只用于删去双层后的比较，未声称它是所有混合窗的最优值。

[第二篇](https://github.com/openai/math/blob/main/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex) 的主乘积包含邻项，代 N 时 $N-1=H^2(H-1)(H+1)$，$N+1$ 也无可用的单重上界；代 $H^6$ 则还有 $H^6-1,H^2+1$。换测量 B 在原 X 双层对未测二重只给 $-1/4$，以 $\log N/2$ 为高度尺度且二重占满时损失 $1/8$，大于可用余量。两条原估计在该极端同时不足，正权相加无济于事。共轭只是交换计权的两侧。[第四篇](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex) 的 cor:V-CM 要固定 CM 型、稳定性、域次数与局部读取费，不能逐 q 免费挑一侧。[第三篇](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex) 的新变量测量不使同一 t 的幂成为独立变量。尚未导出无条件单重幂界。

## 4　自然提升完全退化

$H^{12}-1=N(H^6-1)(H^2+1)$。模 N 有 $H^6=-1$、$(H^2+1)(H^2-2)=-3$。所以 $(H^6-1)(H^2+1)$ 乘 $(H^2-2)$ 为 6，是单位。除 N 后的几何和逐项余一，于是对 $s\ge1$
$$\gcd((H^{12s}-1)/N,N)=\gcd(s,N).$$
含所有重数。这一直接提升在每个 $q^m\parallel N$ 的原始赋值恰为 m，额外乘子不能隐藏一次免费定位。若 $a=H+cN$，除 N 后一阶修正为 $12cH^{11}$，其系数也是单位，可指定任意剩余值，选出有真 gcd 的值仍需额外信息。独立底数不受此等式限制。$t=5$ 给平衡的 $31635001=4657\cdot6793$，$R_2=P_1=N$；$2\le a<634$ 的 $\gcd(a^{12}-1,N)$ 无真因子（允许等于 N），634 返回 6793。这个搜索例不构成规模保证。

[EcExact.support](../tools/e0a/EcExact.lean) 的条件在每个真实余域中给完整零化理想。N 的因子重数与该理想的素支撑是两个不同问题，不能删去未核支撑或从一次普通扭点自动提升到双轴。旧例 82 仍有 $73^2$，普通 7 阶仍有两个坏轴。以下突破另用乘法结构，不依赖支撑高度。

## 5　临界模数的完整排除

**定理。** $t=2^a3^c,\ a\ge2,\ c\ge0$。$\pi=1+\alpha^4$ 不存在两个非单位因子均模 $\alpha$ 余一的分解。这里 $|\alpha|=\sqrt H$，只刚超过 $N^{1/8}$。结论对任一对因子成立，包括平衡和带重数的情形。

**跳跃。** 反设 $\pi=(1+\alpha x)(1+\alpha y)$。消去 $\alpha$ 得
$$x+y=\alpha k,\quad xy=\alpha^2-k,\quad
x^2+\alpha^2=k(1+\alpha x),\quad k=\alpha^2-xy\in O.$$
保持 k 不动，方程 $u^2+v^2=k(1+uv)$ 可交换，或用 $v'=ku-v$ 换根，$vv'=u^2-k$。在从 $(\alpha,x)$ 出发的轨道中取两范数之和最小的一对。若轨道含零，转下一段。否则用 $r=|u|\le s=|v|,\ z=|v'|\ge s,\ h=|k|$。因 $uv=-1$ 会迫使 $u^4=-1$，不可能。故
$$h\le r^2+s^2,\quad h(rs-1)\le r^2+s^2,\quad s^2\le sz\le r^2+h.$$
推出 $s<3r,\ h\le8$。事实上 $(s^2-r^2)(rs-1)\le r^2+s^2$ 给 $r(s^2-r^2)\le2s$，若 $s\ge3r$ 矛盾。$rs<2$ 时直接用第一式，否则 $s^2+r^2\le4rs$。

若 k 非实，取 $w=v/u$，从 $k=w+1/w-k/(uv)$ 得
$$\tfrac45rs\le|\Im k|rs\le s^2-r^2+h\le2h.$$
因此 $r^2\le20,\ s^2\le28$。实 k 为整数。$|k|\ge3$ 时 $h\le 2+2h/r^2$（用上式的复数恒等式及 $s^2-r^2\le h$），故 $r^2\le6$。0 要求平方根 $i$，$\pm2$ 要求 $(u\mp v)^2=\pm2$，2 惰性，均不可能。$\pm1$ 时 $(2u-kv)^2+3v^2=4k$，拆成两个 O 中因子，每个模至多四，故 $|v|\le4/\sqrt3$。这同样落入前述小盒。

**有限引理。** 盒中可能的 k 用坐标 $a+b\omega\leftrightarrow(a,b)$ 表示为
$$(-5,0),(-4,-1),(-3,1),(-1,-1),(0,-2),(0,1),(1,-3),(2,2),(3,0),(4,3).$$
复核方法为四坐标各从 −7 至 7，按 $1\le\mathcal Nu\le20,\ \mathcal Nu\le\mathcal Nv\le28$ 筛选（坐标至多 $2\sqrt{28/3}$），精确除 $(u^2+v^2)/(1+uv)$，保留 $\mathcal N(ku-v)\ge\mathcal Nv,\ \mathcal Nk\le64$。由于初始方程 $k\equiv x^2\bmod4O$，只剩 $\omega,\omega^2$。各自仅有 $(u,v)=\pm(1,\bar k)$，即 $kv=u$，仍能跳到零。等价有限穷举见 [lo_orbit](../tools/e0a/lo_orbit.py)。这一步验证固定有限引理，不把 t 的抽样当作证明。

**零支。** 从 $(0,l)$ 出发，$k=l^2$。令 $U_0=0,U_1=1,U_{j+2}=kU_{j+1}-U_j$。换根、交换只在相邻项间移动，负下标变号，故 $\alpha=\pm l U_j(l^2),\ j\ge1$，x 是同号相邻项。$j=1$ 时 x 为零或 $\alpha^3$，必有单位因子。$j=2$ 时 $\alpha$ 为立方，但 $\alpha/\bar\alpha=-\omega$ 不是 $\mathbb Q(\omega)$ 中立方（立方根也只能是单位根），矛盾。$d\mid j$ 给 $U_d\mid U_j$，由加法公式或 [LoLift](../tools/e0a/LoLift.lean)。

1. 若 l 为单位，$k=1$ 时序列只取 $0,\pm1$。其余 k 为 $\omega,\omega^2$，模 2 零位恰为 5 的倍数，模 $\lambda$ 恰为 3 的倍数（首个零后下一项非零，乘标量重启）。故 $15\mid j$，而 $\mathcal N U_{15}=90768$ 含 31，与 $\alpha$ 的支撑矛盾。
2. 若 l 非单位，$|k|\ge3$，l 只含 2 和 $\lambda$。$4\mid j$ 时 $U_4=k(k^2-2)$，后因子模至少七。它在 $\lambda$ 处非零（平方模三不为二），在 2 处至多一次，矛盾。
3. 余下 j 有奇素因子 d。$U_d$ 模大于一（从 $|k|\ge3$ 逐步增长），模 l 为 $\pm1$。故 l 只含上述两素中的一种，$U_d$ 只能含另一种。若后者为 $\lambda$，则 $k\equiv1$ 模 $\lambda$，零位迫使 $d=3$。若为 2，$k\bmod2$ 为 $1,\omega,\omega^2$ 之一，零位迫使 $d=3$ 或 5。$U_5=(k^2-1-k)(k^2-1+k)$，两因子模均至少五，公因子整除 $2k$，又与 k 互素，不能都为 2 的幂乘单位。$U_3=(k-1)(k+1)$，两模均至少二，公因子整除 2。故只能都支撑于 2 且一项模等于二，迫使 $k=\pm3$。$l^2=3$ 不可能，$l^2=-3$ 则 $lU_j$ 纯虚，而 $\alpha$ 实部非零。

这排尽所有轨道。特别地，不能只写最小解长度有界就忽略零支，任取 l、$\alpha=l^3$ 时本来就有 $(1+l^4)(1-l^4+l^8)=1+\alpha^4$。$a=1$ 时不套用模四筛，保留 $|k|\le8$ 的 241 个元素，验 $(x-y)^2=\alpha^2(k^2-4)+4k$ 并按 [CM §3](E0a-cm.md) 还原真因子。零支证明仍适用。

## 6　新验式及成本

沿用 [CM §1–2](E0a-cm.md) 的曲线、微分固定方向和商映射 D（倍二）、J（乘 $\lambda$）。$t=2^a3^c,\ a\ge2$。有以下不用 Family 385 的等价命题
$$N\ {\rm prime}\quad\Longleftrightarrow\quad
\exists W\in\mathbb Z/N,\quad D^{a-1}J^{2c}(W:1)=(8:1).$$
因为 $(\alpha)=(2^a\lambda^{2c+1})$，终点 8 的理想是 $(2\lambda)$。对每个 $q\mid N$，按 EcExact.support，乘子 $2^{a-1}\lambda^{2c}$ 没有终端之外的素支撑，几何原像的零化理想恰为 $(\alpha)$。D、J 无公共零，验末式交叉乘法即可。商坐标上的 Frobenius 与某六次单位相差，除去该单位后有 $\rho\mid\pi,\ \mathcal N\rho=q,\ \rho\equiv1\bmod\alpha$，互补也余一。若 N 合成就违反 §5。不需要平方自由、同步不同 q 的单位或另给 L。

反向 N 素时原曲线群为 $O/(\alpha^4)$，有本原 $\alpha$ 点。原始商 U 经 $D^{3a}J^{6c+3}$ 后归一交付 W。投影加自验一共 $4a-1$ 次 D 和 $8c+3$ 次 J。原点只要在该群且同时非二倍、非 $\lambda$ 倍就行，共 $H^4/2$ 点，除六得 $H^4/12$ 个 U。反之成功时原点必保留两处完整赋值，且单位若在模 $2\lambda$ 上同余一便等于一，故原点就在该群。可复用 CM §7 的单字平移重试。独立均匀域元成功率 $H^4/(12N)$，原始 b 位字越界拒绝时为 $H^4/(12\cdot2^b)$，独立重试期望次数取倒数。固定顺序试底另计，不能声称常数次必成。

每 D 三平方二乘，每 J 两平方两乘。生成每次 $5(4a-1)+4(8c+3)$ 个全宽乘积，先齐次自验，只在成功时一 gcd、一次逆和一乘。归一后独验 $5(a-1)+8c$ 个全宽乘积，读 b 位，多长或非规范拒绝，零逆元、零主 gcd、零格、零判别式。$a=1$ 须另计常宽终检。比较的是同一齐次实现，旧固定起点可做预计算，不主张对任意实现最优。下表是 [lo_gate](../tools/e0a/lo_gate.py) 从 2 起顺试，G 含失败、自验、末乘，另付一次 gcd 和逆，V 为冷独验。两列均为平方/普通乘。

|a,c|b|首个 U|G|V|
|---|---:|---:|---:|---:|
|2,0|23|2|27/21|3/2|
|4,0|39|12|561/397|9/6|
|417,0|3343|2|5007/3341|1248/832|
|2,3|61|13|900/817|15/14|
|5,3|85|11|1110/921|24/20|

417 旧零字段固定 64 的重算和独验各 8351，新 G 为 8348 加归一开销，V 为 2080。若允许外传字段，旧直接大小门也可截断，例如取 $2^{2a+2}>H+1$ 的纯二阶，外验 $5(2a+1)=4175$（$c=0,a=417$），旧和窗可再缩，旧临界数域格可到同量级但另付格费。新结果的核心是临界长度下把整个终检删去。不能把 8351 当所有旧方法的下界。相对旧的确定性无字段方案，多传 b 位，有失败或归一代价。固定批宽逐乘实现每步乘法 $O(b^2)$，常数条轨，搬运 $O(b)$ 每层若可同帧交付，保守重复扫描亦含于逐乘平方上界，G 每次、V 仍为 $O(b^3)$。未编译新的双栈 Code，无精确停机步数。上一轮稠密编码、秩与观测限制均保留。

## 7　未知余块、分档与剩余障碍

一般 $t=uv,\ u=2^a3^c,\ K=9u^4$，以 $J_0=KL$ 表示已有的有效模数，L 必须来自同一 q 处的独立完整理想，可取 1。符号见 CM §4、6，至多六类。$R=\sqrt N,\ g=\log_2 R$。以下均以真实上游方向为前提。

**分档。** 小素因子 $q=N^\theta$ 对应 $|\rho|=R^\theta$。窗 $2^j\le|\rho|<2^{j+1}$，$x=(\rho-A)/J_0$。CM §4 的严格式除以主量后，$h/D$ 取最近 $j/g$，极限门槛为 $\log_N J_0>\theta(1-\theta)/2$。具体地 $X=O(2^j/J_0)$，把 $\xi=\log_2 X\le j-\log_2 J_0+O(1)$ 代入
$$D(D-1)\xi+gh(h+1)+2D^2<2Dhj.$$
除以 $gD^2$ 得 $\theta_j(1-\theta_j)-\log_R J_0+O(1/D+1/g)$，$\theta_j=j/g$，舍入的平方误差至多 $1/(4D^2)$。小半径直接枚举。固定正余量先取大常数 D 再取充分大输入，有限剩余可按原整数式细分。端点取整用整数幂比较。若 $\Omega(N)\ge k$（含重数），最小 q 满足 $\theta\le1/k$，故门槛依次为
$$k=3,4,5:\quad 1/9,\quad3/32,\quad2/25$$
各加任意固定正余量。只需搜到 $2^j\le N^{1/(2k)}$。没有找到不证明素性。$N$ 严格在 $(M-1)^2,M^2$ 间，故排尽三因子支后，合数只能为 $p q,\ N^{1/3}<p<\sqrt N<q<N^{2/3}$。§5 的特殊族无需这个承诺。

**全域换取对数因子。** 对任意正整数 T，若 $8TJ_0\ge N^{1/8}$，CM §4 的小半径界改成 $2^j/J_0<2048T$ 时直接枚举，其他窗每轴切长 $\lfloor2^j/(1024TJ_0)\rfloor$。平方盒数 $O(T^2)$，$\xi\le j-\log_2 J_0-\log_2T-9$。用原维数和 LoRate.trade 即得全窗严格界，平移照旧按真实模数 $J_0$，没有声称模数变大。取 $T=b^A$（固定非负整数 A），维数 $O(b)$，窗口数 $O(bT^2)$，仍为确定性多项式位恢复。充分范围扩大到
$$v^2\le1728u^6L^2 b^{2A}.$$
代价是细分，未降低一般最坏幂指数。对 $J_0=N^{1/8-\delta}$ 常数缺口，这样做要指数个盒。上述大小式的增益与低重数结论无关。单用低重数不能使两个平衡素因子的和自动落在小盒，互补复数方向也只有一条积等式。尚未给一般半素数的固定幂改进、无前提廉价 L 或短投影。

## 8　复跑与形式化边界

复验沿用 [上一轮的 Lean 4.36.0 环境](E0a-cm-run.md)。在新的同级目录将当前目录和 ecm 放到 LEAN_PATH 首部，ecm 也放到 PYTHONPATH 首部，保留 split、square、shift 等依赖路径。将本轮 Lo*.lean、lo_*.py 放到新目录后执行以下命令。

~~~bash
set -eo pipefail
opts=(-j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
mkdir -p logs checkpoints tmp
for f in LoRate LoDrop LoLift LoCap; do
  lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o $f.olean $f.lean |tee logs/build${f#Lo}
done
mods="LoRate LoDrop LoLift LoCap"
echo 'import LoCap' >tmp/Audit.lean
for f in $mods; do
  test ! -s logs/build${f#Lo}
  leanchecker -v $f >logs/replay-$f 2>&1 || { tail logs/replay-$f;exit 1; }
  tail -1 logs/replay-$f
  sed -n 's/^theorem \([a-zA-Z]*\) .*/#print axioms BitRace.Low.\1/p' $f.lean >>tmp/Audit.lean
done
lean "${opts[@]}" tmp/Audit.lean >logs/axs
wc -l logs/axs;sort -t: -k2 -u logs/axs | head;if grep -E 'sorryAx|ofReduceBool' logs/axs;then exit 1;fi
for j in gate exact orbit profile;do python3 -Bu lo_$j.py >logs/$j;tail -2 logs/$j;done
sha256sum Lo*.lean Lo*.olean lo_*.py logs/{axs,gate,orbit,exact,profile,replay-*,build*} checkpoints/field-* > tmp/final.sha256
sha256sum -c tmp/final.sha256 >logs/ok; mv -n tmp/final.sha256 checkpoints/final.sha256
wc -l logs/ok;sha256sum checkpoints/final.sha256
~~~

原实验清单的 38 项均通过复核。精确脚本与浮点 [lo_profile](../tools/e0a/lo_profile.py) 分列，后者仅用于探索。

[LoRate](../tools/e0a/LoRate.lean)、[LoDrop](../tools/e0a/LoDrop.lean)、[LoLift](../tools/e0a/LoLift.lean)、[LoCap](../tools/e0a/LoCap.lean) 严格编译和内核重放，27 项公理检查只见 propext、Classical.choice、Quot.sound 的子集。含常数传递、优化分式界、分档、格平移、几何和约化、跳跃和判别式、最小对数值界、递推整除。谱高度理论、整数轨道整体、椭圆曲线桥及运行时未整体 Lean 化。有限表独立整数枚举，非内核反射。实测固定顺序只展示具体轨迹，未将试底耗尽当作合数结论。
