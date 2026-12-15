# E3 第三十九轮 · 斜边投影与互补分支的最高横行

L-prime-certificates-faster-uniform-bit-race。源码 R0210。[云端核验与复现](E3-slant-machine.md)。接[第 38 轮](E3-apex.md)第 2 至 4 节、[第 37 轮](E3-orbit-grid.md)第 3 至 5 节、[第 36 轮](E3-joint-grid.md)和[第 35 轮](E3-lift.md)。证明层级为纸笔推导、有限有理数证书和部分 Lean 引理。

## 1. 结论和量词

取 $\epsilon=10^{-12}$。设 $P=2^j,\ C=1+Pt>1,\ n=1+PC$，j 充分大，且
$$2n\le P^{7+\epsilon}.$$
只给 n，可在长模幂前确定性地给出任一真因子，或者排除所有
$$e=1+Pk\mid C,\qquad n=(1+Per)(1+Pes),\qquad k\ge1,\quad 1\le r\le s.$$
P 从 $n-1$ 完整二部读出。分支使用固定维整数格、固定次数消元和有限个公开尺度窗。不要求输入平方自由、e 或两因子为素、两个短向量独立。指数 $10^{12}/(7\cdot10^{12}+1)$ 严格优于 $1/7$。微小增量来自保守扰动界，没有优化。没有构造完整双栈程序。

令 $E=1+Px,\ Y=1+Py,\ L=1+PER$。真点 $x=k,R=r,y=\ell$，其中 $r+s=1+P\ell$，$t=k+e\ell+e^2rs$。记 $B,c,u,v,V,w$ 为 $n,C,k,r,s,\ell$ 的以 P 为底对数。$P^5k^2r\ell<2n$。以下以极限参数书写，固定次数下的对数高度误差为 $o(1)$。有
$$V=1+w,\quad c=B-1=4+2u+v+w,\quad v\le V,\quad A=1+u,\quad D=A+w,\quad f=1+A+v,\quad G=B-f=1+A+V.$$
f、G 是因子的指数，投影余量另写 $\mathcal G$。高度指变量按相应尺度加权后最大系数绝对值的对数。乘积高度相加的误差由单位球面卷积的紧性控制。

## 2. Laurent 首行

独立复核[研究笔记第 7 节](RESEARCH-PRIME-BRIDGES.md)的双向读数。原始线索是 [Laurent 指标代换](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ec92f7e1052357d77ba003164a2644d51e150ad8/lean/Conjectures/PlanarJacobian/LaurentWindowSubstitution.lean#L55-L80)和[支撑系数约束](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ec92f7e1052357d77ba003164a2644d51e150ad8/lean/Conjectures/PlanarJacobian/BranchCoefficientEncoding.lean#L46-L75)。

设无纯 x 内容的本原 $Q=\sum b_i(x)y^i$ 双次数为 $(p,q)$，$q>0$。令 $\eta=\max(i-\operatorname{ord}_E b_i)$，因 $E\nmid Q$ 有 $0\le\eta\le q$。只在达到最大值时写 $b_i=E^{i-\eta}d_i$ 并取 $f_i=(C/P)^id_i(-1/P)$，其余取零。定义 $F(T)=\sum f_iT^i$，首末非零指标 $I,J$，$h=\operatorname{ord}_1 F$，$g_h=[V^h]F(1+V)$。

把 x 写作 $(E-1)/P$，代入 $E=CT/Y$。每一项的最高 Y 幂至多 $\eta$，等号只用 $(Y-1)^i$ 的首项和 $d_i$ 的 E 常数，故 $[Y^\eta]Q=(CT)^{-\eta} F(T)$。在 $T=1+CZ_1$ 下，记全部 Laurent 系数最小 $\pi$ 进赋值为 $\alpha_\pi$，$\Lambda_C=\sum_{\pi\mid C}\alpha_\pi\log_P\pi$。乘 $C^\eta T^\eta$ 后取 $Z_1^h$ 得
$$\nu_\pi(g_h)\ge\alpha_\pi+(\eta-h)\nu_\pi C.$$
分别展开 $T^{-I}F(T)$ 和 $T^J F(1/T)$ 在 1 的首项，得
$$g_h=\sum_{i\ge I+h}\binom{i-I}{h}f_i=(-1)^h\sum_{i\le J-h}\binom{J-i}{h}f_i.$$
$h=0$ 两者都是 $F(1)$。[SlantTaylor](../tools/e3/SlantTaylor.lean) 按矩递推证明这两个等式，范围外的二项式系数为零。

设 $u>0,\ K=H_Q+A\eta,\ a=V/u,\ b=A/u,\ d=c-1-D=2+u+v$。$d_i$ 为整式，高度至多 $K-Di$，次数至多 $(K-Di)/u$。故
$$\log_P|f_i|\le K+di,\qquad \operatorname{den}_P f_i\le\min(p+\eta,K/u-ai).$$
有限输入用整数次数 $i+\deg d_i$ 清分母。用高下标表示清分母、低下标表示估绝对值，同一个非零整数的素因子贡献不超过绝对值。记 $\mathcal L=\Lambda_C+c\eta$，则
$$\mathcal L\le bK+dJ-aI+(c-a-d)h,\qquad \mathcal L\le K+dJ+(c-d)h+p+\eta.$$
同时保留 $\Lambda_C\le2(p+H_Q)$。$I\ge\eta,\ h\le J-I,\ J\le q$。最高行给 $H_Q\ge(q-\eta)A+wq$。

当 $c=6,u=2/5,w=1/10$，两项原始界为 $K+7i/2,\ 5K/2-11i/4$。$H_Q=q$ 时 $\eta\ge5q/14$，得 $\Lambda_C\le7q-77\eta/20-h/4\le45q/8$。严格含义是固定次数下的上极限。所有高度下
$$\Lambda_C\le\min(25H_Q/4-5q/8,7H_Q/2+7q/2).$$
原直接矩形 $(13/4,1)$ 给 $\Gamma_C=13H_Q/4+p/20+49q/80-5\Lambda_C/8\ge p/20+3q/160$，在两界交点 $H_Q=3q/2$ 最弱。高度趋于无穷也可单用旧界。旧压力参数 $p=5q/2,H_Q=q$ 时至少 $151q/320$。不分 $q=16,20,24$ 或其他固定次数。

## 3. 两种整除的坐标

置 $Z=x+Ey$，则 $1+PZ=EY$，真点 $Z_0=k+e\ell$ 满足 $Z_0-t=-e^2rs$。其尺度为 D。令 $Q^*=E^\eta Q(x,(Z-x)/E)$。逐项整除保证整系数，$E=0$ 处首行有不同的 $(Z+1/P)^i$，不全消失。反代得到 $E^\eta Q$，故无整数内容。在 $\mathbb Q[x,E^{-1}]$ 上为可逆仿射换元，剥除 E 后仍不可约，也无其他垂直因子。记账平方时对原不可约式作实际投影。按 $u,D$ 缩放，$Z-x$、E 主项分别是 Z、$Px$，不同 i 的主项有不同 Z 次数。负幂可先乘 $E^q$ 消除，归一化非零极限不消失。因此 $H_{Q^*}=K$，特别 $K\ge Dq$。

局部令 $E=CU,Z=t+C^2V_0$，则 $Y=(1+PCV_0)/U,\ Z_1=PV_0$。在每个 $\pi\mid C$ 的剩余函数域，这给两个代数独立的坐标 $1/U,\bar P V_0$，分母为 Gauss 单位。去掉最低素数幂再约化，非零首式仍非零，故新 Gauss 总量恰为 $\mathcal L$。这里只换一次坐标。

另有 $F(T)=Q^*(-1/P,(CT-1)/P)$。若 $Q^*$ 的横次数为 $2M$，则 $Z^j$ 行对任一 $f_i$ 的分母指数至多
$$\min(2M+j,\ K/u-aj)\le 2M+(K-2uM)/D.$$
交点在 $j=(K-2uM)/D$。于是还有
$$\mathcal L\le K+dJ+(c-d)h+2M+(K-2uM)/D.$$
下文 M 专指分支横次数，题设 max 系数改写为 $M_0$。

## 4. 斜边投影

用纵界 N，支撑 $0\le j\le N,\ 0\le i,\ i+\lambda j\le zN$，有理数 $z>\max(2,\lambda)$。取
$$ C^{(2N-i-2j)_+}E^i(Z-t)^j $$
并加 $C^{2N}$ 倍环境格，真值被 $e^{2N}$ 整除。支撑向下封闭。每个 $\pi\mid C$ 的三角变换对角 $P^i$ 为单位，代换后符号 $U^iV_0^j$ 互异。故精确指标为 $C^{\sum(2N-i-2j)_+}$，别处指标一。无须分解 C。若 $\delta_*=\deg_{(1,\lambda)}Q^*$，倍式的乘子恰满足 $j\le N-q,\ i+\lambda j\le zN-\delta_*$。这是因两个次数各自的最高齐次部分相乘非零。整数商由 Gauss 引理保证。各素数处乘子指标指数逐项为
$$((2N-i-2j)\nu_\pi C-\nu_\pi Q^*)_+.$$
这是交格而非任取倍式生成的子格。Gauss 可加性来自剩余多项式环无零因子。

列权用 $ui+Dj$。原面积系数 $z-\lambda/2$。若 $\lambda=a'/b'$ 既约，$b'\delta_*$ 整，任意连续 $b'$ 行的
$\lfloor zN-\lambda j\rfloor-\lfloor zN-\lambda j-\delta_*\rfloor$
之和精确等于 $b'\delta_*$，因分数部分遍历平移的完整周期。余段 $O(1)$，乘行号后总误差 $O(N)$，可按周期分块或分部求和。顶部 q 行和其余行的斜带分开计，秩为 $[\delta_*+q(z-\lambda)]N+O(1)$。令 $\lambda=D/u$，斜带列权损失为 $\delta_*uzN^2+O(N)$，顶部损失为 $q u(z^2-\lambda^2)N^2/2+O(N)$。局部活跃三角形 $i+2j<2N$ 在支撑内，面积系数 1。固定宽斜带不交其内部深处，顶部仅切去顶角。平移损失为 $\mathcal L N^2+O(N)$。逆代换 $U=E/C,V_0=(Z-t)/C^2$ 和本原性给每个局部平移量除以 $\nu_\pi C$ 有固定次数上界，故只需处理固定宽边界，无须均匀赋值。

按第 37 轮的饱和交格投影，引入乘法体积增益 $(z-\lambda/2)K$。目标指数乘秩减去投影对数体积，除以 $N^2$ 后所得充分余量为
$$\Gamma=(z-\lambda/2)K+(2A-uz)\delta_*+2Aq(z-\lambda)-uq(z^2-\lambda^2)/2-\mathcal L.$$
当 $w<A$，取 $z=2A/u$ 得
$$\Gamma_*=(2A-D/2)(K-Dq)/u+2A^2q/u-\mathcal L.$$
横次数在主项中精确抵消。在旧压力点至少 $569q/280$。当 $w\ge A$，令 $z\downarrow\lambda$，由 $u\delta_*\le K$ 和负号，极限下界为
$$\Gamma_0=(2A-D/2)K/u-\mathcal L.$$
两式相差 $(2A-D)^2q/(2u)$。只在严格正时取邻近合法有理参数。若尺度无理也先算连续主项，再以有理数逼近。一般斜带损失系数是 $\delta_*[uz+(D-u\lambda)/2]$，顶部为 $q[D(z-\lambda)+u(z-\lambda)^2/2]$，故此逼近连续。

## 5. 解析覆盖

$bD=2+u+w+a$，$\kappa=c-a-d=2+u+w-a$。第 2 节直接给
$$\mathcal L\le b(K-Dq)+cq+M_0(q-\eta),\qquad M_0=\max(2+u+w,a).$$
所以 $w\le A$ 时
$$\Gamma_*\ge (A-w)(K-Dq)/(2u)+q(2A^2/u-c-M_0)+M_0\eta.$$
中间括号为正等价于 $2+(2-c)u+u^2-uw>0$ 和 $1+(4-c)u+2u^2-w>0$ 同时成立。

还可以去掉较差一支。$h\ge1$ 时整数值多项式 $\binom{i-J+h-1}{h-1}$（负上标按下降积定义）在 $J-h+1,\ldots,J-1$ 为零，在 J 为一。低阶矩消失，故 $f_J$ 用 $i\le J-h$ 整数组合表示。$h=0$ 直接用原界。又 $C^J$ 与 P 互素，清掉 $P^{J+\deg d_J}$ 后得到非零的 $C^J$ 倍数。比较两端
$$cJ-K/u+aJ\le\log_P|f_J|\le K+d(J-h),\qquad dh\le b(K-DJ).$$
若 $\kappa>0$，代入得
$$\mathcal L\le b(1+\kappa/d)(K-Dq)+(c+a)q-a\eta-(d-bD\kappa/d)(q-J).$$
在 $u\ge1/4,v\ge1/2,2u+v+w\le2+\epsilon$，$u\le.751,\ w\le1.501-2u,\ d\ge2.5+u$。$\kappa>0$ 迫使 $u>.4$。当 $.4<u\le.5$，$\kappa\le.5,\ bD\le7,\ A-w\ge.699$。当 $.5<u\le.751$，$\kappa\le1.45,\ \kappa\le2u-.05,\ bD\le6.1$，且 $3(A-w)\ge A(4u-.1)$（代 w 上界，所得凹二次式两端均正）。两段均有 $d^2\ge bD\kappa,\ (A-w)d\ge2A\kappa$，详见 [SlantBound](../tools/e3/SlantBound.lean)。$\kappa\le0$ 时直接舍去 $\kappa h$。因此
$$\Gamma_*\ge q(2A^2/u-c-a)+a\eta,\quad 2A^2-u(c+a)=v+2u^2-1+(6-c)(1+u).$$
特别在 $c=6$ 时 $v+2u^2>1$ 足够，等号留给证书。

## 6. 公共曲线的新限制

**回到第一层。** 沿用第 38 轮的 C、n 双模交格。本轮在 $u\ge1/4$ 改用 $0\le j\le25,\ 0\le i\le\min(61,40+j)$，n、C 的目标幂分别为 11、13。两组移位分别降低双次数相同的量再降 x，或只降 x，展开封闭。包括各自的模幂整格并用 Bézout 求交。逐项计数
$$N_1=1381,\quad \sum i=36615,\quad\sum j=18610,\quad S_n=4136,\quad S_C=2366.$$
把 B、c 上取 7、6，四倍未舍入总余量 $4[N_1(11f+13A)-7S_n-6S_C-u\sum i-v\sum j]$ 在 $(1/4,0),(1/4,5/4),(1/2,1),(1,0)$ 分别为 17277、182、130、6864。由 $u+v\le1.5,\ 2u+v\le2$ 的凸域得严格余量。端点外推时两界分别多 $\epsilon/2,\epsilon$，将 v 降至两界下或将超过 1 的 u 截回 1，改变量至多 $2\epsilon$，连同 B、c 成本远小于 1。取边长 $10^{-4}$ 的闭尺度窗，列权取上端、目标取下端，真实窗损失至多 $(36615+18610+35N_1)10^{-4}+o(1)$，仍严格正。先取固定尺寸再取 j 大吸收 LLL 常数。

取过真点的本原不可约因子 U，实际遍历全部。纯 x、纯 R 见第 8 节。借用第 38 轮第 3 节 $N_0=t-x-E^2R(1-R)$ 和 $y=N_0/(EL)$，取结式，除纯 x 和整数内容后取极小式 Q。内容为零的特殊 x 也逐一求根。分裂时 W 是 U 的互补伙伴，分别过 r、s。自换根时取两份 U、对 Q 平方记账，q 为分支真实 R 次数，$q\le25$。重根固定要求 $r=s$，与奇数和矛盾。第 37 轮的 n 局部 gcd 流程先取真因子，否则 $\Lambda_n(U)=k_0 B,\Lambda_n(W)=(q-k_0)B$。这是把代 $L=nT$ 后清分母的内容与 n 反复取 gcd 的结果，不能预设局部均匀。

**只换第二个变量。** 置 $X=ER,\ L_X=1+PX$，得到
$$\sigma_X=(C-X)/L_X,\qquad Z=(t+X^2-X)/L_X,\qquad Z-t=X(X-C)/L_X.$$
定义 $S=E^\beta U(x,X/E),\ S'=E^\gamma W(x,X/E)$，其中 $\beta=\max_i(i-\operatorname{ord}_E U_i)$，另一支同理。两者整系数且不含 E。由于换根现在与 x 无关，第 37 轮规范式给
$$ S'=\pm L_X^q S(x,\sigma_X)/n^{k_0},\quad \delta=\beta-\gamma,\quad
SS'=\pm L_X^q Q^*(x,(t+X^2-X)/L_X).$$
第一式中的 E 次数必须为零，因代换在 $E=0$ 仍可逆。第二式同理，非恒定有理代换保留非零首行。因此 $\tau=q+\beta+\gamma-\eta$。注意旧记号是 $W=\pm E^\delta L^q U(x,\sigma)/n^{k_0}$，偏移方向不能反。两支 x 次数均为 M，故 $Q^*$ 的横次数正是 $2M$。令 $m,m'$ 为 U、W 横次数。有
$$p=m+m'-q+\beta+\gamma-\eta,\quad 2M\le p+\eta,\quad K\ge(m+m'-q)u+A(\beta+\gamma).$$
前两项来自旧横次数恒等式和 $Q^*$ 的总次数上界，末项用 $H_Q-pu\ge(\tau-q)_+$。

在 $(u,A+v),(u,A+V)$ 下分别记 S、$S'$ 高度为 $H,H'$，即原两高度各加 $\beta A,\gamma A$。旧换根高度和赋值关系变为
$$H'=H+qG-k_0 B,\quad K+q f\le H+H'\le K+qG,\quad
\Lambda_E(U)=\mathcal L/2-\beta c,\quad\Lambda_E(W)=\mathcal L/2-\gamma c.$$
高度夹逼分别将乘积放在两根尺度，另一支高度单调。小尺度分子由 t 主导，大尺度由 $X^2$ 主导，等尺度极限两项都可出现，除以 $L_X$ 后主式是非恒定的 $a_1/X+a_2 X$，不会吞掉非零极限多项式。局部 $E=CU_0,X=CV_0$ 的 S 赋值正是 $\mathcal L/2$，因 $R=V_0/U_0$ 保持剩余域独立性。另保留第 38 轮逐项界，第一支
$$\mathcal L/2-\beta c\le m+H-\beta A-\tfrac12(m+q+\beta-\gamma-m')\min(1,v),$$
第二支交换全部记号。这里放宽向上取整。显然 $H-\beta A\ge mu,\ H\ge q(A+v)$。$S(x,-1/P)$ 非零，清 $P^q$ 后被 $n^{k_0}$ 整除，得 $H\ge k_0 B-q$，另一支同理。

### 6.1 最高 x 行同时使用两种整除

统一记一支为 $(m_i,\beta_i,k_i,H_i,v_i)$，依次代 $(m,\beta,k_0,H,v)$ 和 $(m',\gamma,q-k_0,H',V)$。令 $F_i=A+v_i,\ f_i'=1+F_i,\ l_i=m_i+\beta_i-M$。由 $S_i(x,ER)=E^{\beta_i}U_i(x,R)$ 比较每个 R 系数，$[X^j]S_i$ 的 x 次数至多 $m_i+\beta_i-j$，且至少含 $E^{(\beta_i-j)_+}$。所以 $0\le l_i\le q$，最高 x 行 $T_i=[x^M]S_i$ 的 X 次数至多 $l_i$，其第 j 个整数系数含 $P^{(\beta_i-j)_+}$。

令 $T_i=L_X^a R_0(X)$ 且 $R_0(-1/P)\ne0$，本段 a 为实际消失阶。$R_0$ 是整式，次数 $l\le l_i-a$。从常数项起除 $L_X^a$，前 $l+1$ 项只用前 $l+1$ 个整数系数，故整行可提出 $P^b$，$b=(\beta_i-l_i+a)_+$。在 $L_X=nT$ 的局部格内最高 x 行独立保留原来的整除要求，因换元不涉及 x。令 $R_1=R_0/P^b$，取其高度为 R。$P^lR_1(-1/P)$ 是非零整数，含 $n^{(k_i-a)_+}$，故
$$H_i-uM\ge f_i'a+b+R,\qquad R\ge F_i l,\qquad R+l\ge B(k_i-a)_+.$$
在下文证书区域，$2.25\le f\le3.157,\ G\ge3,\ B\ge6.5$（外推只在 $B>7$，f 的上界仍成立）。于是 $BF_i/f_i'\ge f_i'+t_i$，其中 $t_1=1,t_2=1/2$。第一支可查凸函数 $f+2+2/(f-1)$ 的两端；第二支用 $f-1-f/G\ge1/2$。比较 $a\le k_i$ 与反向，得
$$H_i-uM\ge f_i'k_i,\qquad
H_i-uM\ge(f_i'+t_i)k_i+M-m_i.$$
再用 $R\ge B(k_i-a)-l_i+a,\ B-f_i'\ge2,\ a\le l_i$，分别以 $b\ge0$ 和 $b\ge\beta_i-l_i+a$ 得
$$H_i-uM\ge f_i'l_i+B(k_i-l_i)+\beta_i.$$
因此也可舍去最后的 $\beta_i$，或将它换为 $\beta_i-l_i$。这些都是同一行的必要条件。尤其在 $\beta_i$ 大且 $H_i$ 小时，忽略被提出的 P 幂会损失关键余量。

### 6.2 在 E 零处同时读两支

令 $T_i^0=S_i(-1/P,X)$，其零点 0、$-1/P$ 的重数分别为 $r_i,a_i$，实际 X 次数为 $d_i$。两式非零。首多项式满足
$$r_i\ge\beta_i,\quad r_1+r_2=h,\quad d_1+d_2=q+J,\quad a_1+a_2=q-J,\quad d_i=J+a_i.$$
第一项由 E 整除，第二项因 $Z-t=X(X-C)/L_X$ 在 0 处为一阶。无穷远 $Z\sim X/P$ 给第三项。换根在无穷远对应 $-1/P$，所以 $d_{3-i}=q-a_i$。它还交换 0 与 C，故 $T_i^0$ 含 $X^{r_i}(X-C)^{h-r_i}L_X^{a_i}$，特别 $J\ge h$。

以首系数 $b_i^*$ 比较高度，得到
$$H_i\ge\log_P|b_i^*|+F_i d_i+(c-F_i)(h-r_i).$$
这是提出 $(X-C)^{h-r_i}$ 再用其余部分首系数所得。$b_i^*$ 分母指数至多 $M$，也至多 $(H_i-F_i d_i)/u$，来自整系数横行的实际次数。因此
$$H_i+M\ge c\beta_{3-i}+F_i\beta_i,\qquad
A(H_i-F_i d_i)\ge u(c-F_i)(h-r_i).$$

第 $r_i$ 个 X 系数的分母至多 $P^{\min(M,m_i+\beta_i-r_i)}$。提出 $X^{r_i}L_X^{a_i}$ 后的常数项即这个系数，故其普通对数至多 $H_i-F_i r_i-f_i'a_i$。代局部 $E=CU_0,X=CV_0$ 后读 $U_0^0V_0^{r_i}$，得
$$\mathcal L/2\le cr_i+H_i-F_i r_i-f_i'a_i+\min(M,m_i+\beta_i-r_i).$$
再取 $-1/P$ 处第 $a_i$ 个 Taylor 系数。它非零，分母指数至多 $m_i+\beta_i-a_i$，因为 X 第 j 项分母指数至多 $m_i+\beta_i-j$。普通对数至多 $H_i-F_i r_i-r_i+a_i$，局部 n 赋值至少 $(k_i-a_i)B$（以 $L_X=nT$ 展开）。所以
$$(k_i-a_i)B\le H_i-F_i r_i+m_i+\beta_i-r_i.$$
这些读数保留了实际消失阶和次数下降。证书没有预设 $J=q$、$a_i=0$ 或两支的次数相同于横向上界。

## 7. 有理数证明如何覆盖连续域

按 q 归一化所有次数、重数、高度和局部总量，即在公式中令 $q=1$。把参数取为 $(u,v,t')$，$t'=7-B$，$w=2-2u-v-t'$。下文先取 $t'\ge0$。小 k、小 r 分流见第 8 节。剩余有两块。

* $v\ge1/2$，第 5 节未直接覆盖的点满足 $v+2u^2+(1+u)t'\le1$。由 $2u^2\ge3u/2-9/32$，落入 $u\ge1/4,v\ge1/2,t'\ge0,3u/2+v+t'\le41/32$。这里 $w<A$。
* $v\le1/2,w\ge1$，即 $u\ge1/4,v,t'\ge0,2u+v+t'\le1$。沿 $3u+v+t'=1$ 分为 $w\ge A$ 小四面体和外部三块。令 $O=(1/4,0,0),X=(1/2,0,0),Y=(1/4,1/2,0),Z=(1/4,0,1/2)$，切面在三条边 OX、OY、OZ 的交点依次为 a、b、c。取 $Oabc,abcZ,abYZ,aXYZ$。直接沿截面与外面的对应三角形作棱柱三角剖分，或比较有向体积和共面内侧。只在第一块用 $\Gamma_0$。这一块不枚举进位。事实上 $\ell=\theta_0+Pd_0-k+r(r-1)$ 给 $F_0+d_0EL=0$，符号为正，$d_0=-F_0/(EL)$ 可在找根后精确恢复。即便 $w>1$，所用格也没有该坐标。

**反设三种投影均不严格正。** 第 4 节给 $-u\Gamma_*$ 或 $-u\Gamma_0$ 非负。第 37 轮的矩形投影对任一支及合法参数 $0<T<\min(1,z),0\le R<z$ 给以下余量非正（这里 R 为投影参数）：
$$\begin{aligned}
\mathcal G_i={}&z(H_i-\beta_i A-m_i u-qv_i)-(quz^2+m_i v_i)/2\\
&+Tf_i'(m_i+qz)-B(m_i+q)T^2/2-k_i B((1+z)T-T^2)\\
&+R[A(m_i+qz)-\mathcal L/2+c\beta_i]-cqR^2/2 .
\end{aligned}$$
与第 2、3、5、6 节必要条件合并。按顺序的未知非负向量为
$$(q,m,m',\beta,\gamma,k_0,H,K,\mathcal L,h,J,\eta,M,r_1,a_1).$$
首列 q 归一为 1。高度和次数不作网格抽样。[搜索器](../tools/e3/slant_cover.py)的 0 至 34 行为前述基本界、两个分支旧界和新投影反设；35 至 37 行为 $r_i\ge\beta_i,a_2\ge0$；38 至 59 行每支 11 条为第 6 节末两小节的界；60 至 62 行为带 P 因子的高度界和 $p+\eta\ge2M$。以后每行是 $-\mathcal G_i$。检查器从齐次形式另行生成全部系数。用 $u,D>0$ 清分母，各行对三参数至多二次，证书区域中 $v<1,V\ge1$。覆盖只需选定的有限个合法参数。

每个母四面体先最长边二分 5 次。对每个叶顶点 i 求一组非负有理乘子，和至多 1。它们对各行的线性组合为二次行向量 $R_i(P_0)$，$P_0$ 表示三参数。令 $R_i[j,k]$ 为该二次式在顶点 j、k 的极化，即两倍中点值减去两端平均。以重心权 $\lambda_i$ 组合 $\sum_i\lambda_i R_i(P_0)$，其三次 Bernstein 系数为
$$\big(R_i[j,k]+R_j[i,k]+R_k[i,j]\big)/3.$$
包括重复指标，逐坐标全部严格小于 $-1/4000000$。因此与非负未知向量点乘严格负，和反设矛盾。独立[复核程序](../tools/e3/slant_verify.py)无需规划器，检查路径前缀互斥、二进 Kraft 和一、乘子、合法参数、三次系数及逐片最低余量。五块分别有 1951、54、52、425、1157 叶，合计 3639 叶，每叶 20 组三次系数，每组 15 个坐标。这是对整个单形的证明。该余量属于反证组合，不能当作每个格的单独余量。

**越过 7。** 设 $-\epsilon\le t'<0$。若 $v\ge1/2$ 且第 5 节未解决，则 $3u/2+v\le41/32+2\epsilon$。若 $v\le1/2,w\ge1$，则 $2u+v\le1+\epsilon$。把 $t'$ 提到零，按需先减 v 至其下界，再减 u 至其下界为止，使点回到对应四面体，每坐标移动至多 $2\epsilon$。取新点的重心权及乘子，冻结它们，在真实点重算不等式。检查器逐顶点核验二次组合每个普通单项式系数绝对值至多 100，三变量连常数仅十项。坐标绝对值小于 1，故每列改变量至多 $4000\epsilon$。若分支跨过 $w=A$，两种反设行仅差 $(2A-D)^2q/2$，跨界时 $|2A-D|\le10\epsilon$，且乘子和至多一。总损失小于 $1/4000000$。第 6 节的 $f,G,B$ 界和 $v<1,V\ge1$ 在这些实际点仍成立。于是邻域仍有严格正余量。

## 8. 从公开输入到完整排除

1. **小 k。** $u\le1/4$ 用第 35 轮非对称一元移位，$d=287,a=60$，宽 $1/1000$。最高窗
$$2\cdot60\cdot288-(6+\epsilon-1/4+1/1000)60\cdot61-(287-60)(288-60)/4>0.$$
其他窗更强，足以吸收取整和 LLL。固定 k 后，对 $1+PeR\mid n$ 作一元未知因子恢复。若已知 R 先验 $\gcd(R,n)$，否则 $1+PR+P^2Rx$ 同法。具体对模 N 的未知约数 $\ge P^F$ 和根上界 $P^v$，首项可逆时取移位 $N^{(a-i)_+}(x-z)^i$，$a/d$ 近 $F/\log_P N$，严格条件 $F^2>v\log_P N$。此处分别由 $(2+u+v)^2-Bv>0$（$v\le1.5+\epsilon/2-u$）及 $(2+u+v_i)^2-Bu>0$（$u\le1+\epsilon/2$）保证。根和候选逐项回验。
2. **首位有界。** $u\le1,v\le1/2,w\le1$ 时，在 $k,\ell\le P,r^2\le P$ 下 $\theta=k+\ell-r(r-1)\equiv t\bmod P$ 只试常数种。第 35 轮的本原不可约三次
$$F=(L(1+PE[1+P(\theta-x+R(R-1))-R])-n)/P^3$$
在 $E=CU_0$ 处常数为 $-C/P^2$，其余项带 C；在 $L=nT$ 处常数为 $-n/P^3$。故总量精确为 c、B。取 $(z,T,R)=(1,1/5,1/5)$，$H_F\ge2+2u+3v$ 给
$$\mathcal G\ge28/5-u/10-3v/10-12B/25-13c/50\ge43/100-O(\epsilon).$$
3. **其余（含 $u>1$）。** 第 6 节第一层给非零关系。按第 5、7 节取严格正投影。任何真分解都在某个匹配窗、某个因子及某个投影被捕获。

**微扩的首位例外。** 在 7 端点，$rs\ge P$ 给 $C\ge(P+1)e+P^2e^2$ 和 $e<P^2/\sqrt2$，因此 $k<P$。微扩后若 $u>1$，则 $u\le1+\epsilon/2,\ v+w\le\epsilon$。不枚举 k 的进位。用第 6 节产生关系，令 $x_0=(K-Dq)/q$。第 5 节倒数第二式仍成立，因为 $\kappa>0,\ d^2>bD\kappa$（此处 $d\ge3,\ b\le2,\ D\le2.001,\ \kappa\le2.001$）。结合未吸收前 $h\le q$ 的估计，得
$$\Gamma_*/q\ge .99+.99x_0-\min(2.001,1.34x_0)>0.$$
这里 $2A^2/u-c-a\ge.99,\ (A-w)/(2u)\ge.99,\ b\kappa/d\le1.34$。在两段交点检查即得。此补段避免将超出 P 的 k 错作常数个提升。

**中间端点的独立核对。** 在 $B\le33/5$，$u\le.3$ 可换用 $d=999,a=232$、宽 $1/1000$ 的第 38 轮参数，连续界余量 $.01$。其余 $v\le.5$ 时 $w\le1$，不计 C 的原三次余量 $22/5-13u/10-3v/10-12B/25$ 至少 $.042$。$v\ge.5$ 时 $u\in[.3,.55],w\le1.1-2u$，第 5 节的两个多项式分别至少 $2-4.7u+3u^2\ge129/400$ 和 $-.1+.4u+2u^2\ge1/5$。这条短证明已经过 $5/33$，完整证书还越过 $1/(3+\sqrt{13})$。

**整数原像和窗口。** 以上分流用实际输入的不等式，极限恰在交界时采用该分流的闭包，不据极限推断有限进位。对匹配真点，第一层 LLL 多项式高度有固定上界，因加权范数上界为固定幂。因子高度由乘积界控制，固定次结式及本原部分高度仍有固定上界。所有整数指标有界，可固定子列。各连续参数在闭有界域中，所有反证均有严格余量，包括两种斜边公式交界。若没有统一正量，可取收敛子列使全部可用投影余量非正，与上述分流矛盾。零余量的单一公式从不单独承担边界。

先选足够细的有理尺度覆盖和逼近参数，再取固定足够大格尺寸，最后让 j 足够大。也可并行枚举尺寸和窗宽的有限方案，按精确体积不等式寻找一套全覆盖参数。固定次数的高度常数可用单位球面有理网格和卷积 Lipschitz 界证出，局部条带可用逆代换次数界，格点用有限求和。每个列权用窗上端向上取二幂，目标用下端。算法遍历所有窗，不必求实际对数或分解模数。这里证明存在固定选择，未给优化后的第二层统一 N 和最小 j。

用有理正交投影和 HNF 保留整原像。交格饱和于原格，体积比即投影体积，乘曲线的最小奇异值由固定次数卷积下界控制。对匹配窗，取非零投影向量，LLL 损失和环境维数平方根由严格余量吸收。求值向量正交于倍式空间，原像值是整除目标的倍数且绝对值严格更小，故为零。原像非倍式，与实际本原不可约曲线无公共分量。用非零结式、整根隔离、逐项回代及真因子检验。不可约非垂直式在固定整数 x 处不能恒零。若需计数，先平移避开孤立点的两坐标，再作正整数权幂代换，每点得到两权乘积个不同原像。普通 Bézout 因此给加权次数乘积除以两权乘积的界，含奇异点。此步骤在公共分量排除以后才使用。

**与母题的距离。** 结构排除本身不能判素。仍需例如第 34 轮 Fold 的三个检查 $3^{PC/2}=-1\bmod n,\ 3^C\ne3\bmod n,\ 3^{(C-1)/2}=-1\bmod C$，或其他已证的同一真因子方向和整除条件。已核对[统一制证第 31 轮](worklog/2026-12-14-interval-order.md)的实际阶截断。7 端点的 e 上界和余一类仍允许数量随 P 增长的 k，没有由此推出小规模匿名覆盖，未构造阶乘。E0a 的 TriFive、StarSame、StarLegacy 提示优先用精确商和余式，但其特殊下降没有作为本证明前提。仍缺一般输入的上游覆盖、恶意字段、首停、完整固定双栈时钟以及实际代价。未作研究台证明提交。
