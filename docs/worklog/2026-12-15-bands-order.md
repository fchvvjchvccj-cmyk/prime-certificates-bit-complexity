# 第三十七轮　分档导子与统一素性证据的 7/2 次上界

2026-12-15　L-prime-certificates-faster-uniform-bit-race　研究记录

## 1　主张、边界与复审

**纸笔定理。** 以 $b$ 表示输入 $n$ 的位长。存在一对统一算法，验方在每个充分大的整数和任意证书上确定性地用至多 $b^{7/2+o(1)}$ 位操作。任意接受都推出素性。对每个充分大的素数，生成方用公平随机位，计入失败、清理和完整自验，获得一份通过证书的期望费用至多 $b^{7/2+o(1)}$。一次有界尝试允许返回失败。证明无 GRH，不对输入取平均，不需要分解 $n\pm1$。证书长 $2kb+O(W^2)=b^{1+o(1)}$，其中 $W=\lceil\lg(2b)\rceil$，$\lg=\log_2$。

使用可按地址访问、付位长及寻址费用的快速位模型，整数乘除及首一多项式乘余用准线性算法，$\widetilde O$ 隐去 $b$ 的多对数。文中矩阵算法固定在程序里。没有给出实用起点。程序对公开参数不足者返回失败，本文只要求充分大素数的完备性。单次失败不能判合数。若只谈存在性，有限例外可用固定截断以下的试除处理，本文未实现这种非显式截断。**未证明冻结双栈严格二次预算，未作平台证明提交，也不主张文献优先权。**

复审顺序为[第 36 轮](2026-12-15-split-order.md)、[分块方案](2026-12-15-jac-blocks.md)、[分块代码](../../tools/race_jac_blocks.py)、[RacePeriod](../../research/uniform/lean/RacePeriod.lean) 与 [RaceSplit](../../research/uniform/lean/RaceSplit.lean)。另查验实际 [race_period](../../tools/race_period.py) 的矩形和子域算术。本轮完成独立推导和程序后对照了同日新增的[并行研究](2026-12-15-graded-audit.md)的不同参数。下文逐档独立，主证明只用题给的 $W$ 幂，第二遍也在平方根附近。两篇旧稿的审阅结果如下。

* **3.8。** 修订后的矩形成立。初稿的双满宽只给格点碰撞，$(b,U,k,e)=(5,1,1,6)$ 时 $462<1024$，单靠这个比较不能排除。第 2 节保留修订版。两次分布的余量为 $.70<1.43/2$、$1+2(.21)=1.42<1.43$、$1.43<2.88/2$，第二层每个好模供给指数 $1.45>.90$。两种投影均使 $m,h\le b^{.74+o(1)}$。旧 $u\ge b^{.8}$，$s/m\sim b^{.398}\sqrt u$，与范数允许量的比为 $O(W/b^{.002})$，局部根号量除以它为 $O(b^{-.003})$，$s/(mP)=O(b^{-.002})$。旧六边形取的是实际轨道阶，面积 $3L^2$，临界等号用离散极限。即使改用第 4 节的较宽矩形与普通类数也成立。Kummer 3.8，逐项求和 3.78，整数范数树 $Prh+Prb$ 至多 3.33，子域幂 3.64。把每个共轭都扩成 $b$ 位再逐个乘会到 4.07。导子与辅助表可确定全筛，坏字段、非单位、任一回代或顶验错直接拒。
* **原相对损失。** 令 $\Delta$ 为第 4 节行列式。单位 $u/\bar u$ 是单位根，模 $1-\zeta_r$ 余一，故在 $\mu_r\cap K$ 内，是域内单位根的平方。单位指数为一。实分式理想若在 $K$ 主化，生成元在大域唯一分歧点的赋值是 $2h$ 的倍数，局部参数与共轭之比为 $-\zeta_r$，故生成元与共轭之比也余一，除去单位可取实生成元。实类群扩张单射。[相对类数公式](https://cm.osu.cz/sites/default/files/contents/22-2/cm022-2014-2_133-140.pdf#page=6)与 $|2-\chi(2)|\ge1$ 给 $h^-\Delta\le 2r\Delta^2/2^m\le2r(mh^2)^m$。这是有限对照中沿用的宽松界。主方案全额付普通类数，不依赖这项精化。
* **3.6。** $e\ge16k^2bU$ 配两个半宽使格点多于 $e$，两整数之差严格小于 $2^{e-1}$，降阶单位条件足够。光滑投影的单次奇素因子必须确实出现在原阶里。以 $Z=2^{\lceil\sqrt W\rceil}$ 计，$D_0\asymp b^{.4}W^4$，$Y\asymp b^{1.8}Z^{12}$，低阶损失 $O(bZ^6D_0^2)$，$X=Y^2 Z^2$ 足够，$D\le b^{.8+o(1)}$。$P\sqrt{D_0}/b\gg W^2$、$\sqrt{UD_0/b}/\lambda\gg W$ 使两个截断项在各档均够用。筛表、前段、范数和长幂均至多 3.6，整数建列与换基至多 3.4，分块恢复 2.6。公开计划须先确定，坏证书不能启动慢分支。分块脚本是算术对照，调用方负责筛素和边界检查。其旧生成元搜索可耗 $O(r^2)$，在新首档会超支，第 5 节另换搜索。
* **形式化边界。** RaceSplit 的 Bézout、延拓和计数有给定域与根的前提，RacePeriod 的碰撞、分离、求根与投影有明确假设。下文验证这些前提所需的数域、分布、计时推导仍属纸笔。

## 2　前段与证书

先拒绝 $n<5$、偶数和完全幂（研究入口不处理 2、3）。完全幂可逐指数 $2,\ldots,b$ 二分底，每指数 $O(1+b/i)$ 次比较，截断快速幂，合计 $\widetilde O(b^2)$。取
$$U=\lceil\sqrt b\rceil W^{18}.$$
它最终小于 $b/2$。按序试 $k$，在 $\ell-1\mid k$ 的素数中按升序乘至首次 $e\ge4k^2 bU$。[Bernstein 定理 5.2 证明引用的 Odlyzko–Pomerance 乘积定理](https://cr-yp-to.viacache.net/primetests/quartic-20060914-ams.pdf#page=9)取目标 $b^3$，有 $k\le\exp(O(\log\log b\log\log\log b))$ 可达该目标。故扫描至 $\lceil b^{.001}\rceil+\operatorname{bitlength}(b)^2$ 最终足够，首个 $k=b^{o(1)}$，$e<4(k+1)k^2bU=b^{3/2+o(1)}$。要求 $n>k+1$、$e\mid N-1$，$N=n^k$。素数端由费马和平方自由成立，合数过门也有 $(n,e)=1$。

证书前 $2k$ 个 $b$ 位系数均须小于 $n$，给出首一 $k$ 次 $F$ 的低位及 $a\in R=(\mathbb Z/n)[T]/F$。后面每档只收一个 $\operatorname{bitlength}(Y)$ 位 $r$。次序、长度、次数、取整与素数表均公开重建。拒缺字段、超界、尾随数据，流式读取只多查一个结束符。令 $z=a^{(N-1)/e}$，在 $R$ 验 $z^e=1$ 和每个 $\ell\mid e$ 的 $\sum_{i<\ell}z^{ie/\ell}=0$，在 $R[X]/(X^e-a)$ 验
$$(X-1)^N=zX-1.$$

假设有 $q\mid n$ 素且 $\lg q\le U$。取 $F$ 模 $q$ 任一不可约因子得到 $Q=q^j$ 元域，$j\le k$。几何和迫使 $z$ 精确 $e$ 阶，因为 $q\nmid e$。故 $a\ne0,1$。任一几何根 $\xi^e=a$ 满足 $\xi^Q=z^c\xi$。非零 $y_i=z^i\xi-1$ 升 $N$ 次平移一格（顶验代入 $z^i\xi$ 且 $N\equiv1\bmod e$），升 $Q$ 次平移 $c$ 格。总次数至多 $e-1$ 的 $e$ 元非负单项式在此处取值互异。相等会平移到全部 $e$ 个不同的 $z^i\xi$，两个次数小于 $e$ 的一元多项式遂相同，再由互异根 $z^{-i}$ 的重数恢复指数。

令 $A=\lfloor(e-1)/(kU)\rfloor$、$B=\lfloor e/(A+1)\rfloor$。验 $(A+1)(B+1)>e$、$kbB<e$ 和
$$\binom{2e-1}{e-1}>2^{kUA+kbB}.$$
$B\le kU$，故右侧指数小于 $5e/4$，中央项至少 $2^{2e-1}/(2e)$，最终成立。矩形内有两点给出相同的 $ci+j'\bmod e$，相应 $Q^iN^{j'}$ 互异，因为 $n$ 还有异于 $q$ 的素因子。两个幂的差多项式在所有单项式值处为零，次数上界与严格比较矛盾。无需相信 $F$ 不可约，也不要求 $n$ 平方自由。此处仍可算前段的二项式，逐项乘除上界 $e^{2+o(1)}$。第 4 节完全省去大端各档二项式。

素数端抽 $2kb+2$ 个公平位，模 $n^{2k}$ 后按基 $n$ 展开，每个向量概率至少为均匀的 $3/4$。均匀首一不可约比例至少 $1/(2k)$（真子域并界，$k=1$ 直接成立），其上随机 $a$ 成功比例 $(1-1/N)\varphi(e)/e\ge(1-1/N)/(1+\omega(e))$，此处 $\omega(e)$ 计不同素因子数，由第 $i$ 个素数至少 $i+1$ 得到。Frobenius 给顶验。费用按 $k$ 方向朴素、$e$ 方向快速卷积，首一约化和 $X^e=a$ 折回，$kb$ 位指数，总计 $eb^{2+o(1)}$。

## 3　逐档供给及随机选择

从 $J=U$ 开始，$2J<b$ 时建档并把 $J$ 翻倍。若最小素因子还未排除，则 $U<x=\lg q<b/2$。半开区间 $[J,2J)$ 连续覆盖，末档允许越过 $b/2$。共 $O(W)$ 档，生成与验证都不读 $q$。每档独立设
$$
D_0=\lceil b/J\rceil W^4,\quad Y=\lceil b^3W^{12}/J^2\rceil,\quad
X=Y^2W^{20},\quad T=\lfloor\sqrt Y/W^{10}\rfloor,\quad P=J.
$$
一致有 $4bW^{12}\le Y\ll b^2/W^{24}$，$\lg X,\lg Y,\lg T\asymp W$，$T\asymp b^{3/2}/(JW^4)$，$T/D_0\gg\sqrt b/W^8\to\infty$。以下所有常数都与档号和具体输入无关。

**第一遍。** [Vaughan 讲义第 3 页](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)给出对所有模数至 $Q$、各互素类最大误差、端点至 $v$ 的上确界求和的无条件界
$$
\sum_{l\le Q}\max_{(a,l)=1}\sup_{w\le v}|\psi(w;l,a)-w/\varphi(l)|
\ll_A v(\ln v)^{-A}+\sqrt v Q\ln^6(vQ).
$$
两遍可取 $A=6$。对素数 $t\in[T,2T]$ 取模 $4t$ 的唯一互素类 $3\bmod4$、$1\bmod t$。用 $v=Y,Q=8T$ 对两端相减，素数定理给加权主项
$$\frac{Y}{4}\sum_t\frac1{t-1}\asymp Y/W,$$
误差 $O(Y/W^4)$。每模的高次素数幂权至多 $O(\sqrt Y\log^2Y)$（逐指数计数），总计 $O(Y/W^8)$。去权后有 $\gg Y/W^2$ 对。删 $t^2\mid r-1$ 至多 $O(Y/T+T)=o(Y/W^2)$ 对。三种不同标签会给 $r-1\ge T^3$，而 $T^3/Y\asymp\sqrt Y/W^{30}\gg\sqrt b/W^{24}\to\infty$。故最终每个 $r$ 至多重计两次。这只用于供给估计，有限验方无需测 $T^3>Y$。

**逐输入删项。** $r\mid n$ 或 $d_*=\operatorname{ord}_{\pm,r}(n)<D_0$ 的不同素数 $r$ 全部整除
$$n\prod_{i=1}^{D_0}(n^{2i}-1).$$
位长至多 $b(1+D_0(D_0+1))+1=O(bD_0^2)=O(Y/W^4)$，故坏素数个数也受此界。该乘积只用于证明。

**第二遍。** 取 $v=X,Q=Y$，模 $r$ 余一。$\sqrt X=YW^{10}$ 给总误差 $O(X/W^4)$，去高次素数幂总损失 $O(Y\sqrt X\ln^2 X)=O(X/W^8)$。主项 $X/(2(r-1))\ge X/(2Y)$。因 $P\ln X\ll bW=o(X/Y)$，少于 $P$ 个素数的模数各消耗 $\gg X/Y$ 误差，至多 $O(Y/W^4)$ 个。两遍在全部模数上用定理，再扣坏集，无须稀疏族的分布定理或任何条件独立。故每档好 $r$ 至少 $cY/W^2$ 个。素数端最终 $n>X$，自动与全部辅助素数互素。

**投影。** 写 $(r-1)/2=tz$。$r\equiv3\bmod4$ 与 $t\parallel r-1$ 保证两个因子奇且互素。若 $t\nmid d_*$ 取 $h=t$，否则取 $h=z$。$d_*\mid tz$，由 RacePeriod.projected 的两分支计算（RaceBands.keep 直接验证选择式）
$$
d=\operatorname{ord}_{\pm,r}(n^h)=d_*/(d_*,h)=
\begin{cases}d_*&t\nmid d_*,\\t&t\mid d_*.\end{cases}
$$
因此 $d\ge D_0$。设 $H$ 为阶 $h$ 的子群。由 $h$ 为奇数知  $u^h=\pm1\iff u\in\pm H$。故 $d$ 正是 $n$ 在模掉 $\pm H$ 后的阶。令
$$D=(r-1)/h=2m\le\max(Y/T,4T)=O(\sqrt Y\,W^{10})=O(b^{3/2}W^{16}/J).$$
$D=O(b/W^2)$，$D\lg(2r)=O(b/W)=o(b)$。这里第一支可以超过 $\sqrt Y$。

**抽样和复算。** 每档至多 $W^4$ 个独立的 $\operatorname{bitlength}(Y)$ 位公平字，区间外直接算失败，单字成功率至少 $c/(2W^2)$。档失败至多 $\exp(-cW^2/2)$，全部失败事件的并至多 $O(W)\exp(-cW^2/2)=o(1)$。不同档无需概率相乘。与前段分配独立币，单次完整成功质量 $b^{-o(1)}$。上限按一次有界尝试计算，整次失败可从新币重来。只发首个合格 $r$，验方重做区间、素性、分解、同余、最小合格 $t$、$t\ge D_0$、两次实际阶、尺寸保护 $D\operatorname{bitlength}(2r)<b$、门槛及下述筛。存在多个合格 $t$ 时每一个都可用。绝不从证书读矩阵、辅助素数表、阶或中间值。

试除 $r,r-1$ 到平方根，$n$ 先模 $r$，阶可在小模数上循环至 $r$。仅对 $X/2\le 1+ir\le X$ 建标记。对筛到 $\sqrt X$ 的每个素数 $\ell\ne r$，从满足 $i\equiv-r^{-1}\bmod\ell$ 且 $1+ir\ge\ell^2$ 的首位起按步长 $\ell$ 划去。每个合数由最小素因子命中，不删素数本身。标记数至多 $\sum_\ell(1+X/(r\ell))$，按序取最早 $P$ 个，逐个验 $p\nmid n$。成本 $\widetilde O(\sqrt X+X/r+r+b+Pb)$。若 $p\mid n$ 本轮直接拒该选项。首档全筛 $X$ 将到 $b^{4+o(1)}$，不允许。

## 4　大端可靠性与线性门槛

令 $E=\mathbb Q(\zeta_r)$，$K=E^H$，$\Gamma=\operatorname{Gal}(K/\mathbb Q)$，$\tau$ 为复共轭。因为 $h$ 奇，$\tau\ne1$，$K$ 为次数 $2m$ 的循环 CM 域。对每个 $p$ 取精确 $r$ 阶特征的 Jacobi 和 $J_p=J(\chi,\chi)$，$B_p=N_{E/K}J_p$，验
$$ B_p^n=\sigma_n B_p\pmod{n\mathcal O_K}. $$
第 6 节给出精确实现。素数时 Frobenius 使它恒真。以下固定合数情形实际覆盖 $x=\lg q$ 的档，$y=n/q>1$。$r,p$ 均不除 $n$。$q,y$ 可以有公共因子，但乘法独立，因为已排除完全幂。

**局部容量。** $q\ne r$ 保证模 $q$ 为有限域的直积。考虑其单位中同时满足 $z\tau z=1,z^n=\sigma_n z$ 的群 $L_q$。在此代数上 $z^q=\sigma_q z$，消去自同构得 $z^y=\sigma_y z$。扩至代数闭包，几何坐标由 $\Gamma$ 标号，负向取逆。设 $q,y$ 在 $\Gamma/\langle\tau\rangle$ 生成子群的阶为 $a$，则 $d\mid a\mid m$，有 $m/a$ 个轨道，各可由一个初读值决定。取
$$0\le i\le\lfloor\sqrt{ab/x}\rfloor,\qquad
0\le j\le\lfloor\sqrt{ax/b}\rfloor.$$
点数严格大于 $a$。两个不同整数 $q^i y^j$ 方向相同或相反，各至多 $2^{2\sqrt{axb}}$。符号由这两个点固定，每个初读值满足指数为两数之差的绝对值或两数之和的根方程。故
$$
\lg |L_q|\le m/a+2m\sqrt{xb/a}
\le L=m/d+\lceil2m\sqrt{2Jb/d}\rceil .
$$
不能先把碰撞矩形里的 $a$ 换成 $d$。整数实现取 $\lceil\sqrt{\lceil8m^2Jb/d\rceil}\rceil$。

**共同符号作用。** $J_p\bar J_p=p$ 来自非平凡特征 $\chi,\chi^2$ 的 Gauss 和模长，故 $B_p\bar B_p=p^h$。在 $p$ 选 $\zeta_r\mapsto w$ 对应的素理想，$w$ 见第 5 节。第 5 节的二项式给 $w^a$ 处小半侧零、大半侧非零。完全分裂与乘积式使小半侧赋值恰为一。设 $\mathfrak p$ 是所选点在 $K$ 下的素理想。$U_p=B_p/\bar B_p$ 及其共轭模 $q$ 在 $L_q$ 内。对陪集 $C$ 以最小正代表计
$$
\epsilon(C)=\sum_{a\in C}\operatorname{sgn}(r-2a),\qquad
\Theta=\sum_{C\bmod\pm}\epsilon(C)\sigma_C^{-1},\qquad
(U_p)=(\mathfrak p/\bar{\mathfrak p})^\Theta.
$$
每对相反陪集取一侧。取范数时相加的是同一陪集的赋值。全部 $p$ 共享同一作用，调整所选侧会同时改变两个符号。

在负部分上这是带符号的 $m$ 阶置换矩阵的线性组合。按 $\Gamma$ 的全部奇特征对角化，特征值（可换逆特征）为
$$\sum_{1\le a<r/2}\chi(a)=(\chi(2)^{-1}-2)B_{1,\chi},\qquad B_{1,\chi}=r^{-1}\sum_{a=1}^{r-1}a\chi(a).$$
等式由 $2a\bmod r$ 重排。奇特征拉回为素导子的非主本原奇特征，Dirichlet 非消失与函数方程给 $B_{1,\chi}\ne0$，参看 [Qin–Sun 第 2 节](https://arxiv.org/pdf/2612.17054#page=8) 的特征计算。只用无条件恒等式，不用该文的条件性导子供应。于是 $0<\Delta=|\det\Theta|\le r^m$。即使 $m$ 偶也用带符号回绕，不能无符号循环。在几何范数一群 $(\overline{\mathbb F}_q^\times)^m$ 上 Smith 对角化给核点数至多 $\Delta$，$q\mid\Delta$ 时仍是上界。

**计数。** 周期整基见第 6 节，嵌入绝对值至多 $r$，Hadamard 给 $|\mathrm{disc}K|\le(Dr^2)^D$。Minkowski 类代表范数至多 $\sqrt{|\mathrm{disc}K|}$，以 $\zeta_K(2)\le\zeta(2)^D<2^D$ 加权计整理想，得 $h_K\le(Dr^2)^D2^D\le r^{4D}$。

每个 $p$ 的共轭理想对各选一侧，共 $mP$ 个不同的一次素理想。允许重复，恰取 $s$ 个的积 $W_i$ 共 $M=\binom{mP+s-1}s$ 种。按普通类分组，类内固定 $W_0$，写 $W_i/W_0=(v_i)$，$z_i=v_i/\bar v_i$，在 $q$ 上均为单位。$z_i^\Theta$ 与对应 $U_p$ 共轭的有符号积同理想，商是各嵌入绝对值一的单位，故为单位根。它在 $\mu_{2r}$ 内，$n$ 奇使 $\sigma_n$ 与升 $n$ 次相同。故 $z_i^\Theta\bmod q\in L_q$，类内不同读数至多 $\Delta |L_q|$。

若 $z=z_i/z_j\equiv1\bmod q$，令 $\mathfrak a=\bar W_i W_j$，则 $(z)\mathfrak a=W_i\bar W_j$。若 $z\ne1$，$(z-1)\mathfrak a$ 是非零整理想且包含于 $q\mathcal O_K$，从而
$$q^{2m}\le N((z-1)\mathfrak a)\le 2^{2m}X^{2s}.$$
$z=1$ 则由两侧支撑不交迫使 $W_i=W_j$。取 $\lambda=\operatorname{bitlength}(X)$、$s=\lfloor mJ/(2\lambda)\rfloor$。$J>2$ 时 $m+s\lg X\le m+mJ/2<mJ\le mx$，类内必单射。于是
$$
2^{s-1}\le M\le h_K\Delta|L_q|\le 2^{(4D+m)\operatorname{bitlength}(r)+L}.
$$
左侧只需 $2\le s\le mP$，因为 $\binom{2s-1}s\ge\binom{2(s-1)}{s-1}\ge2^{s-1}$。验方检查这些前提和
$$\boxed{s-1>(4D+m)\operatorname{bitlength}(r)+L}.$$
即可拒合，无需算 $M$。一致地 $\lambda=\Theta(W)$，左边除以 $m$ 至少 $J/(2\lambda)-2$，右边除以 $m$ 至多 $9\operatorname{bitlength}(r)+2+2\sqrt2 J/W^2$，因为 $dJ\ge bW^4$。$J\ge U$ 使右边为左边的 $o(1)$，且 $P=J$ 足够。至此不依赖真实 $q$ 的任何外报信息。

## 5　恢复和与相对范数

沿用分块代码。此节 $k_p=(p-1)/r$ 为偶数。试 $i=2,\ldots,k_p+1$ 取首个 $w=i^{k_p}\ne1\bmod p$，由多项式根数必有，阶正好 $r$。令 $\chi(x)=\zeta_r^j$ 当 $x^{k_p}=w^j$，$\chi(0)=0$。写 $C(T)$ 为按 $\chi(x)\chi(1-x)$ 计数的次数小于 $r$ 的多项式，忽略 0 和 1。则 $C(1)=p-2$，$J_p=C(\zeta_r)$，且对 $1\le a<r$，
$$
C(w^a)=\sum_{x\in\mathbb F_p}x^{ak_p}(1-x)^{ak_p}=
\begin{cases}0&2a<r,\\
-\binom{ak_p}{(r-a)k_p}&2a>r.\end{cases}
$$
指数范围只可能含一次 $p-1$，符号用 $k_p$ 偶，大侧非零。每个系数在 $[0,p-2]$ 内，故逆变换的标准剩余就是整数。保留零频，不能少一维。用 $-aj=((a-j)^2-a^2-j^2)/2\bmod r$ 和一次循环卷积作逆变换，除 $r$ 在模 $p$ 上合法。

求全部 $(ik_p)!$ 时，把每段切成宽 $\lfloor\sqrt p\rfloor$ 的块和一个尾部。长度 $l$ 的积多项式 $\prod_{i=1}^l(X+i)$ 用乘积树，在所有段起点多点求值。整块数 $O(\sqrt p)$，尾部依二进制每长度至多 $r$ 处，逐段前缀相乘。含搜索 $w$，每个 $p$ 为 $\widetilde O(\sqrt p+r+p/r)$。这些算术只用 $O(W)$ 位模数。

大环先在 $(\mathbb Z/n)[T]/(T^r-1)$ 保持长度 $r$ 的循环数组。$\sigma_g$ 按乘 $g$ 置换指数。取 $H$ 生成元 $g$，$V_i=\prod_{0\le j<i}\sigma_{g^j}J_p$，用 $V_{2i}=V_i\sigma_{g^i}V_i$，奇数另乘下一项，最终 $V_h$ 映至 $B_p$。生成元通过枚举 $a^h=1$ 及每个 $\ell\mid h$ 的 $a^{h/\ell}\ne1$ 求得，$h=1$ 直接取一。每个 $p$ 的倍增只需 $O(\log(h+1))$ 次全宽卷积和置换，总 $\widetilde O(Prb)$。循环数组中 $H$ 不变性由构造保证，乘以 $n\bmod r$ 的置换也保持它。

## 6　周期、矩阵和回代

$\zeta_r^i$（$1\le i<r$）是 $E$ 的整基，因可用 $1=-\sum_{i=1}^{r-1}\zeta_r^i$ 替换。取 $H$ 不变格得到 $K$ 的整基 $\eta_i=\sum_{a\in C_i}\zeta_r^a$，$C_i$ 为陪集，$C_0=H$，$\eta=\eta_0$。循环数组取各代表 $c_j$ 的系数减去常数即得坐标。$1$ 的坐标 $v$ 全为 $-1$。$\eta\eta_i$ 中指数 $c_j$ 的出现次数按第一个加数计，指数零出现 $h$ 次当且仅当 $C_i=-H$，所以左乘矩阵为
$$
A[j,i]=\#\{a\in H:c_j-a\in C_i\}-h\,1_{C_i=-H}.
$$
建陪集表后扫每行的 $h$ 个差，略过差零，最后扣常数。$Dh=r-1$，计初始化共 $\widetilde O(r+D^2)$ 小位操作。与直接按每个列对枚举 $h$ 次相比，差表省掉一次 $D$。

从 $K_1=[v]$、$A$ 开始，保留 $K_i=[v,\ldots,A^{i-1}v]$ 与 $A^i$，用
$$K_{2i}=[K_i,A^i K_i],\qquad A^{2i}=(A^i)^2$$
倍增到至少 $D+1$ 列，截取 $0,\ldots,D$。每轮至多两次补零方阵乘法，轮数 $O(\log D)$。

**合数模与有理算法。** 只需有理域上的精确矩阵张量指数小于 $5/2$，可用 [Coppersmith–Winograd 讲义](https://www-auth.cs.wisc.edu/lists/theory-reading/2009-December/pdfmN6UVeUiJ3.pdf#page=1) 和[任意域的张量秩上界资料](https://github.com/thomasahle/matrix-multiplication)。不依赖最优小数或外部库在本项目重放。由指数定义，存在固定边长 $w>1$ 和精确秩 $R<w^{5/2}$ 的有理双线性恒等式。若从算术直线程序出发，分别保留两组输入次数各至一的四个齐次部分，每个乘法至多产生两个新的双线性乘积，常数损失可由严格指数差吸收。也可以枚举有限有理表并逐项查恒等式至首次成功，所需常数独立于 $b$。

把左右输入线性式和输出线性式分别按整表共同分母清除，得到整数算法，单层结果是 $cAB$，$c>0$ 固定。补至 $w^\ell$ 阶，递归时每个孩子返回同一倍数 $c^{\ell-1}$，父亲按整数线性组合得到 $c^\ell AB$。最顶层按项在整数中精确除 $c^\ell$，再模 $n$，无需 $c$ 模 $n$ 可逆。输入用 $[0,n)$ 代表，沿递归输入线性组合每层只放大固定倍，叶只做一次整数乘法，输出组合每层再放大固定倍。故中间有符号位长至多 $2b+O(\ell+1)$。每层按块读写与线性组合总操作按 $R^i(w^{\ell-i})^2$ 计，$R\ge w^2$，所有层、补零、精确除法和倍增合计 $\widetilde O(D^\alpha b)$，$\alpha=\log_w R<2.5$。每次矩阵乘完即还原和取模，避免跨次累积。脚本以 FLINT 整矩阵乘积取模核等式，没有声称它在任意尺寸选用此算法。

**换基。** 由 $\mathrm{Tr}(\eta_i)=-1$ 读出各列迹，Newton 恒等式重建 $f(X)=\prod_i(X-\eta_i)$。验所有分母 $1,\dots,D$ 为单位、$f(\eta)=0$，多项式扩展欧几里得逐个验非零除式首项为单位，验 $f'$ 的逆。遇到非单位直接拒。对充分大素数，每对不同共轭的差是非零代数整数，绝对范数至多 $(2h)^D\le(2r)^D<n$，模 $n$ 的几何点上不会重合。Vandermonde 保证幂基，$f'$ 可逆。这里用单个差，不要求整个判别式小于 $n$。

整基的迹配对为 $r1_{C_i=-C_j}-h$，由全域迹求和后除以 $h$ 得到整数恒等式，无需模 $n$ 除 $h$。对待换元 $u$，利用配对和幂列求 $s_j=\mathrm{Tr}(u\eta^j)$，$0\le j<D$。取
$$g(X)=\left\lfloor f(X)\sum_{j=0}^{D-1}s_jX^{-j-1}\right\rfloor_{\ge0}.$$
这是 $\sum_i u_i f(X)/(X-\eta_i)$，$u_i$ 为对应嵌入值，由无穷远展开得出。故 $gf'^{-1}\bmod f$ 在 $\eta$ 取值为 $u$。对 $B_p,\sigma_n B_p$ 各自换基且逐坐标回代，之后在首一模 $f$ 下验长幂相等。即便合数上没有证明完备的幂基，消去式和两次回代已使接受推出真等式。Newton、求逆与回代每次 $\widetilde O(D^2b)$，普通多项式长除的各轮商次数和不超过 $D$，连同每轮一次更新也只用二次个标量操作。长幂用快速首一余式每次 $\widetilde O(Db^2)$。

## 7　最坏路径账本

以下每行按单档上界（前段只付一次）。取 $J\ge\sqrt b W^{18}$，$r\asymp Y$，$P=J$。访问、读写、整理与清零按实际位宽收费。

|项目|费用依据|$b$ 指数上界，另加 $o(1)$|
|---|---|---:|
|前段及完全幂|$eb^{2+o(1)}+e^{2+o(1)}+\widetilde O(b^2)$|3.5|
|导子和辅助筛|$\widetilde O(W^4(YW^{20}+b+Pb))$|2|
|分块恢复|$\widetilde O(PYW^{20})=\widetilde O(b^3/J)$|2.5|
|相对范数|$\widetilde O(Prb)=\widetilde O(b^4/J)$|3.5|
|周期矩阵及列|$\widetilde O(r+D^2+D^\alpha b)$，$\alpha<2.5$|小于 3.5|
|迹换基、回代|$\widetilde O(PD^2 b)=O(b^4 W^{32}/J)$ 再乘多对数|3.5|
|子域长幂|$\widetilde O(PDb^2)=O(b^{7/2}W^{16})$ 再乘多对数|3.5|

每次选择只做小模计算、参数检查和筛。大矩阵初始化在已过导子范围、阶和尺寸之后。验方对每档重建一次，生成方先按抽字上限选择再从头调用同一验证器，成功后写证。解析、计划、抽字、基 $n$ 展开和读尾成本均在前段之内，生成币可预分配定长字块。末项失败也按全额付费。工作空间按已分配块初始化，销毁时逐位清零，失败出口不扫描未读的证书尾，均可由累计写入量支付。$O(W)$ 档和所有抽样仍为多对数因子。独立新尝试按最坏单次费用除以成功下界给素数上的期望。没有把失败时已经完成的平方视为免费，也不把组合量、理想或真实因子作为计算输入。

**与冻结题的距离。** 这里计单次证书生成公平树及重试期望，未把随机访问、矩阵递归、卷积搬运、字段和工作区清零编译成冻结 Code。仅靠全带扫描模拟随机访问，保守平方损失可到 $b^{7+o(1)}$，不能给出双栈的严格二次比较。当前收费下，若首档换成 $b^\rho$，Kummer 上界指数 $3+\rho$ 与全宽相对范数 $4-\rho$ 在 $\rho=1/2$ 相交。这个优化限于本表，并非对所有算法的下界。

## 8　独立备选与适用范围

保留 [Baker–Harman 型光滑导子方案](2026-12-15-jac-blocks.md)，用 [Lichtman 定理 1.1](https://arxiv.org/pdf/2211.09641#page=1) 取位移 1、光滑指数 $.30$ 保证二分区间内 $\gg Y/(\ln Y)^C$ 个素数。此备选也可以按每档各自选导子做到 3.5。具体令 $Z=2^{\lceil\sqrt W\rceil}$，改用
$$U'=\lceil\sqrt b\rceil Z^{10},\quad
Y'=\lceil b^3 Z^{12}/J^2\rceil,\quad X'=(Y')^2Z^2,$$
$D_0,P$ 不变。无需 $r\equiv3\bmod4$。从 $[Y'/2,Y']$ 去掉 $r-1$ 含 $a^2$ 且 $a>Z$ 的，损失 $O(Y'/Z)$。写 $r-1=2^u A B$，$A$ 为精确出现一次的奇素因子积，$2^u B\le2Z^3$（重数至少二时指数不超过半指数下整的三倍）。删 $r\mid n$ 或通常阶至多 $2Z^3D_0$ 的，按通常阶乘积损失 $O(bZ^6D_0^2)=O(Y'W^8/Z^6)$。第二遍分布取 $Q=Y'$，误差指数另取大于 $C+2$，仍有足量好导子。

用 $n^{(r-1)/\ell}\ne1\bmod r$ 认出 $A$ 中属于实际阶的各 $\ell$，乘积超过 $D_0$。若有一项过线单取，否则累乘至首次过线，得 $D_0\le M\le\max((Y')^{.30},D_0^2)$。取 $D=2^uM$，$h=(r-1)/D$，后者奇且与 $M$ 互素，故 $M\mid d$。于是
$$D\le 2Z^3\max((Y')^{.30},D_0^2),\qquad
D\ll b^{3/2+o(1)}/J.$$
后一式用 $J\le b$ 及 $J\ge\sqrt b$，分别比较 $b^{.9}J^{-.6}$ 和 $b^2/J^2$。首档控制全部档的 $D\lg(2r)$，两项次数分别至多 $b^{.60+o(1)}$ 与 $O(bW^8/Z^{17})$，故仍为 $o(b)$ 位对数范数。线性门和费用表原样适用。每档抽 $Z$ 次，漏失至多 $\exp(-cZ/W^C)$，这是独立备选的重试上限。主方案的 $W^4$ 次上限来自更强的明确密度。备选只作纸笔推论，未将这一参数塞入主验证器。

## 9　云端复核、反例与续算

本轮源码 `R0434`，见[验证及生成对照](../../tools/race_bands.py)、[测试](../../tools/race_bands_test.py)、[局部证明](../../research/uniform/lean/RaceBands.lean)。依赖第 36 轮矩形修订 `R0435` 和分块版本 `R0436`。本地仅编辑、传必要文件、核对源码哈希与提交。按项目指南在独立数据盘上复核，冻结入口与第 36 轮一致。

* **合数反例。** $118901521=271\cdot541\cdot811$。各 $q-1\mid n-1$，每个 $q\not\equiv1\pmod{23}$ 但 $q^{11}\equiv1\pmod{23}$。取 $r=23,h=11$，全分圆域没有完全分裂，二次子域却在三个点都分裂。$\sigma_n$ 在子域恒等，CRT 使每个元素都过裸顶验。$[15000,30000]$ 的 65 个辅助素数全部误收。投影阶仅一，不能过所需门槛。这是漏检条件的反例，未得到完整验证器的误收。
* **有限入口。** $n=1361129467683753853853498429727073175131$，131 位，固定 $U=63,k=1,e=10010$，单档 $D_0=30,Y=400,X=10^6,T=30,P=150$。给定测试币字依次 $2n,0,225,223$，最后 $r=223,t=37,h=3,m=d=37$，$a=2$。271 位证书生成自验与独验均通过，每次 150 次顶验，末素数 978079。只在测试调用方固定有限入口，采用上轮 covers 的相对类数、细分区间、六边形及精确二项式。**新线性门在此例失败，正式渐近入口明确拒绝此串。** $r=283$ 只筛到 131 个，不能取 150 个。还查了截断、后缀、字符、越界系数、零元素、合数导子、同位长合数、6561 次抽样耗尽和第 150 项算完后注入失败。故障注入只验证拒绝路径。
* **位长算术。** $b=2^{256}$ 时无档，$2^{384}$ 时 37 档中 13 档还不能用 $T^3>Y$，$2^{512},2^{1024}$ 分别 93、331 档均通过这项。所有非空组逐档检查 $T\ge D_0$、投影次数上界、删项尺度、供给主项及按 $r\le Y,d\ge D_0$ 放宽的线性门。没有构造这种位长的 $n$、导子、素数表或证书，不能从这些数值断言解析起点。
* **算术对照。** 390 组等差筛与小范围全筛相同。两种投影各 1312、8512 组，含 16 个多标签导子。5552 列与逐次循环卷积相同。全环长幂对照有 120 项素数、262 项合数，另 47 组提前拒绝。重跑原分块脚本得到 135 个符号矩阵、5872 组投影、209 组系数、153 组范数和原例 83 次顶验。全筛只供小例测试。
* **Lean 4.36.0。** RaceBands 严格编译与 leanchecker 内核重放通过。10 项公理输出仅含标准公理。cover、keep、repeated、radicand、central、linear、normRoom、contradict 分别覆盖二倍区间、指定投影、三个标签的乘积矛盾、根号比较、组合下界、线性比较、范数预算及给定计数上界后的矛盾。double、lift 只证幺半群倍增与重复左乘。未形式化两次 BV、数域理想、整个 Kummer 排除、矩阵秩算法、完整程序可靠性或冻结计时。

云端目录 `${WORKDIR}`。用 python-flint 0.8.0。复算先核对独立挂载和检查点。以下在云端已备好的目录中运行，复算命令保留产物在数据盘。清单 `checkpoints/final.sha256` 有 21 项，清单自身 SHA-256 为 `原校验值已省略`。

```bash
set -e
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
export LEAN_NUM_THREADS=1 PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH
cd verify
sha256sum --quiet -c ../checkpoints/final.sha256
nice -n 15 python3 -Bu race_jac_blocks.py
nice -n 15 python3 -Bu race_bands_test.py
nice -n 14 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/RaceBands.olean RaceBands.lean
nice -n 15 leanchecker -v RaceBands
```

源码、原有依赖和输入的哈希逐个比对，所有运行日志、编译物与检查点只在云盘。后续降阶需同时压低小端扩张维数和每档全宽范数的费用，或改善逐输入低阶删项且保留可投影次数。提高常数速度不改变上述指数。
