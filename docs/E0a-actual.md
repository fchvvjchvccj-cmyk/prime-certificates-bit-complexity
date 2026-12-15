# E0a · 未知实际阶、短商与两个模数的联合证明

2026-12-13，任务 L-prime-certificates-faster-uniform-bit-race。分支 研究版，起点 R0016，源码 R0017，脚本补检 R0018。沿用[三次环同步](E0a-cubic.md)的记号。Lean 命名空间 BitRace.CubicGate.Actual。下文 $\Phi(x)=x^2+x+1$，$N=\Phi(n)$，$b=n.\mathrm{size}$。冻结命题未解。

## 只用下界判素

**定理。** 设 $n>1$ 不是平方数。只需存在某个素因子 $p\mid n$，以及整数 $d\mid N$，满足 $p\equiv1,n,n^2$ 三者之一模 d。给定 $1\le D\le d$，设偶数 n 时 $s=1$，奇数时 $s=2$。若

$$\Phi\left(\left\lfloor\frac{n}{sD+1}\right\rfloor\right)<D,$$

则 n 为素数。不需要知道 d，也不要求所有 p 有同一 d。见 [CubicActual](../tools/e0a/CubicActual.lean) 的 rearrange、oddGap、both、prime 和 [CubicSharp](../tools/e0a/CubicSharp.lean) 的 window、sharp。

**证明。** 反设 $n=pq$ 合数，故 $q>1$，允许 q 合成或含 p。由 $d\mid N$ 得 n 与 d 互素且 $n^3\equiv1\bmod d$。两因子的剩余类只能在交换后为 $(n,1)$ 或 $(n^2,n^2)$。第一种取 $x\equiv n,y\equiv1$，此时不能随意要求 $x<y$。第二种取 $x=\min(p,q)$，$y=\max(p,q)$，非平方保证 $x<y$。两种都给出

$$xy=n,\quad x\ge2,\quad d\mid\Phi(x),\quad d\mid y-z,\quad y>z,\quad z=1\text{ 或 }x.$$

第二种的整除用 $n^4\equiv n$。故 $y\ge d+1$。若 n 奇，d 也奇，$y-z$ 是正偶数，从而 $y\ge2d+1$。所以 $D\le d\le\Phi(x)$ 且 $x\le\lfloor n/(sD+1)\rfloor$。全部步骤允许 $d=1$、$3\mid d$ 以及重因子。

因 $\Phi(x)\le7x^2/4$，得到用户提出的 $4d^3<7n^2$。奇数时 $x\ge3$，$\Phi(x)\le13x^2/9$，故 **$36d^3<13n^2$**。用 D 替换 d 后，违反任一适用的严格不等式即可判素。

**紧性与例外。** 取任意素数 $p>3$，$d=\Phi(p)$，$n=p(2d+1)$。有 $p\nmid2d+1$，故非平方。$n\equiv p\bmod d$，$d\mid N$，在 $\mathbb F_{p^3}$ 范数一群可取恰有此阶的根，$\sigma$ 取 p 次幂。此时 $D=d$，短商恰为 p，等号不能纳入通过条件。$d^3/n^2\to1/4$。把 2 改为 1 给偶数族，极限为 1。这证明只用一个局部轨道和数值下界时，$2/3$ 指数不能再降。不排除增加全体素因子或其他结构前提。

$n=p^2,d=\Phi(p)$ 时 $d\mid N$，$p\equiv n^2\bmod d$，且 $4d^3\ge7n^2$。还有真正的环反例。在模 p 的不可约三次环选取 $\sigma$ 为 p 平方次幂，取范数一群生成元。因 $p\nmid d$，它可唯一提升为模 $p^2$ 的 d 次单位根，所有共轭相容，顶层和降阶都过。样例通过把范数一原像升到 p 次幂消去核，核在模 $p^2$ 下指数至多 p。已在 $p=5,7,11,13,17,101$ 复现。$243=3\cdot81$ 有 $d=13$ 的同步轨道，说明不可假定两个因子互素。

## 上游形式化及无投影入口

设 $R=(\mathbb Z/n)[X]/(X^3-tX^2-(t+3)X-1)$，$\sigma X=-1-1/X$。验证 $\gcd(n,t^2+3t+9)=1$。每个 $p\mid n$ 上三个根 x,y,z 互异，依次满足 $xy=-1-x,yz=-1-y,zx=-1-z$ 及和为 t。

[CubicFrob](../tools/e0a/CubicFrob.lean) 的 factor 从这四个关系导出范数一和分解。common 在特征 p 的域中证明有**同一个** $v\in\{x,y,z\}$，使任意自然数系数的二次表示 $f$ 满足 $f(x)^p=f(v)$。其依据是 Frobenius 保持多项式，且 $x^p$ 必为三根之一。因此一次选根可在所有见证之间复用。short 从 $a^M=b^M=1,\ a^A=b^B,\ A\equiv Bn\bmod M,\ (B,M)=1$ 推出 $a^n=b$。actual 从 $a^n=b,b^n=c,abc=1$ 及同一根处的 Frobenius 选择，推出 $d=\operatorname{ord}(a)\mid N$ 和同步轨道。shanks 对 $a=x$ 还利用 $x\ne y$ 排除 $d=1$。

直接取 $M=N,\alpha=n-\omega,A=n,B=1$，则 $\beta=(n-\omega)/\alpha=1$。**生成时无需长投影。** 最简见证就是 X，只需传 t，可检查 $X^{n+1}=-X-1$。该等式等价于 $X^n=\sigma X$，随即对任意范数一见证 w 如要使用 $w^n=\sigma w$，仍须特别注意非素数上 n 次幂一般不保持加法。仅对 X 及其共轭的乘积、商自动传递。对 $w=(X+c)/(\sigma X+c)$，一般必须另验 $w^n=\sigma w$，或直接以它为顶层见证而省去对 X 的幂检验。回归脚本中正例采用 $c=0$，此前仅验证 X 的定向不足以通用于任意 c，最终代码对部分分解路径另查 w。

即使 $3\mid N$，上述整式恒等式仍成立。此时 $n\equiv1\bmod3$，$v_3(N)=1$。若需剔除 3，可改取 $M=N/3$，$\beta=1-\omega$，即一次共轭商。若用下文的余因子三倍增益，必须令 $3\nmid C$，例如把 3 放入 F 并验对应降阶。双模数特例在 $3\mid N$ 时不能默认可用。

这里的 Lean 定理从指定域和根关系出发。由整数证书构造商环、将判别式和范数的互素条件传到所有素因子、生成和计时尚未整体形式化。

## 部分分解和未知余因子可以有交集

给定 $N=FC$，只核验 F 的完整分解。在同一域根处检验

$$
w^n=\sigma w,\quad \operatorname{Norm}(w)=1,\quad
w^{N/\ell}\ne1\quad(\ell\mid F\text{ 素}),\quad w^F\ne1.
$$

设 $N=dk$。每个降阶不等式说明 $\ell\nmid k$，于是 $(F,k)=1$，$F\mid d$。写 $d=Fa$，则 $a\mid C,a>1$。若 C 的每个素因子都至少 B，则 $d\ge FB$。**没有使用 $(F,C)=1$**。若两者共用某个素因子，该素因子的降阶已经保证 $w^F\ne1$。不能把降阶指数 $N/\ell$ 换成 $F/\ell$，例如 $F=7,C=13,d=13$ 时后者也非一。见 [CubicLink](../tools/e0a/CubicLink.lean) 的 force、rough 及 CubicFrob.partialOrder。

实施时可以把所有差的环范数相乘，与 n 互素就保证每个素因子的每个根上都成立。只验乘积非零也可选中一个 p，需同时有顶层等式，利用 $p\nmid N$ 及[上轮逐次提升](E0a-cubic.md)的论证。不能把不同 p 的非零证据相加。多点方案在同一根上取各阶最小公倍数，公共置换保证同一指数，从而得到生成子群的阶。若要给出单点，仍须付合成费用。

**无需分解 C 的粗糙证书。** 设 $3\nmid C$，$H=2^{k+1}$，提供整数 z 满足

$$z^{H/2}\equiv-1\pmod C.$$

对每个素数 $r\mid C$，z 的阶恰为 H，且 n 模 r 阶为 3。故 $3H\mid r-1$，可以取 $B=3H+1$。CubicSharp.block 和 certify 把这个判据接到实际阶和短商。若构造者不知道 C 的分解，不保证能求出 z。更一般地，若只想检查满足条件的一块，可令 $C'=\gcd(C,z^{H/2}+1)$，剔除 3 后对 $C'$ 认证，改查 $w^{N/C'}\ne1$，同时保持 F 的全部降阶。因 $C'\mid C$，$d/F$ 不整除 $C/C'$，所以含有某个 $C'$ 的素因子。此变体是纸笔推论。

**整数实例。** $n=1979,t=2,c=0,F=13,H=8,z=33809$。$C=73\cdot4129$，验证只用 $z^4=-1\bmod C$ 和 $3\nmid C$，不读取 C 的分解。$D=325$，商为 3，$\Phi(3)=13<325$。脚本生成 z 时使用分解和 CRT，不能据此给出无分解生成器。另一例 $n=67,t=3,F=7,C=651$ 有 $7\mid C$，用于复验重叠降阶。

**何时值得用。** 若 F 已知，window 还能把候选限制为
$$2\le x\le \lfloor n/(sFB+1)\rfloor,\quad \Phi(x)\ge FB,\quad x\equiv n\ \text{或}\ n^2\bmod F,\quad x\mid n.$$
因此 $n<sF^2B$ 时每类至多一个候选。若只用阶大小，$FB$ 需约 $n^{2/3}$，而上轮已知精确同步模数 F 时约 $n^{2/5}$ 就可走两判别式和小因子门。若 $F=O(n^{2/5})$，单用大小需要 $B=\Omega(n^{4/15})$，上述短区间的常数个候选保证也需约 $n^{1/5}$ 的 B 才能在该尺度满足该充分条件。逐个试除到这个量级超过位长的任意固定次幂。并非所有验证粗糙性的方法都有此下界。若已有精确 F 的终检适用，应先用它。

## 不需要 N 或 n−1 分解的双模数充分条件

给定 $H\ge2$ 的分解，$n>1$ 非平方，$n\le H(H-1)^2$。在 n 上用三次环 X 的定向检验，得到对**每个** $p\mid n$ 有一个局部阶 $d_p>1$ 整除 N 且符合轨道。另在 N 上核验

$$
z^{Hn}=1,\qquad \gcd(z^H-1,N)=1,\qquad
\gcd(z^{Hn/\ell}-1,N)=1\quad(\ell\mid H\text{ 素}).
$$

**结论为 n 素。** 取最小素因子 p，若 n 合成写 $n=pq$，$q\ge p$。任取 $r\mid d_p$ 素。由辅助条件，模 r 的 z 的阶为 $Hk$，其中 $k\mid n,k>1$。故 $k\ge p$，$Hp<r\le d_p$。排除 $p\equiv1\bmod d_p$。另外两支给出 $d_p\mid\Phi(p)$ 且 $q>d_p$，相等因子已排除。于是

$$Hp<d_p\le p^2+p+1,\qquad p\ge H-1,\qquad n=pq>Hp^2\ge H(H-1)^2.$$

矛盾。这里粗糙度下界随假设中的最小因子自动提升。见 CubicLink.cross、link、auxiliary、paired。需要最小 p 上的局部结论，仅知道某一个 p 不够。此证明不存在用 n 已素作为前提的循环。

**强限制。** 一旦 n 素，对任意 $r\mid N$，有 $k=n$，故 $r\ge Hn+1$。若 N 合成，$N\ge(Hn+1)^2$ 不可能，故 N 也素，并有 $H\mid n+1$。这条路线同时证明一对素数。它无法覆盖 N 合成的一般输入，特别是 $3\mid N$ 的大输入。H 本身也是传统 $n+1$ 判据可用的信息，不能宣称此联合判据的成本优于已有算法。

当 H 是二幂时，第一和第三项合成 $z^{Hn/2}=-1\bmod N$。若 n 和 N 都素且 $H\mid n+1$，可均匀选非零 a，令 $z=a^{(n+1)/H}$。此时 z 均匀分布在阶 Hn 的循环群内。通过两检验的比例为 $(1-1/n)/2$，因为指数须奇且不是 n 的倍数。采用两个独立随机字，分别为 b 位的 t 和 N 位长的 a，超范围及 a 为零时失败。由上轮定向参数计数，在该合格族上 $n\ge7$ 时成功率至少 $1/64$，用到 $(n-1)/(3\cdot2^b)\ge1/8$，$(N-1)/2^{N.\mathrm{size}}\ge1/2$，$(1-1/n)/2\ge1/4$。若一次全叶最坏费用 T 已知，归一化制证费用至多 $64T$。样例顺序找小参数，概率论针对独立抽样。

## 免分解生成和认证之间的距离

**纸笔计数。** 固定素数 n 上的好定向 t，仿射直线种子 $w=(X+c)/\sigma(X+c)$ 不需要投影。补入无穷远点后是阶 N 群中的 Singer 差集。阶为 d 的子群若截得 k 点，有 $k(k-1)\le d-1$，故至多 $1+\sqrt d$ 点。于是对任何固定常数 L，

$$
\Pr_c(\operatorname{ord}w\le L n^{2/3})
 \le \tau(N)(1+\sqrt L\,n^{1/3})/n=O_L(n^{-1/6}).
$$

最后一步仅需 $\tau(N)\le C_0N^{1/4}$，对素数 $r\ge16$ 有 $e+1\le 2^e\le r^{e/4}$，其余有限个素数各取 $\sup_e(e+1)r^{-e/4}$。该结果证明大阶点充足，不能用于在合数上容忍任何误判。

在已给定合格 $F,C,z$ 且 $C>1,3\nmid C$ 的部分分解路线，两个独立标量可获得常数比例。各降阶的坏子群指数为 $\ell$，额外 $w^F=1$ 的坏子群指数为 C。由上轮直线的陪集方差，单次坏率至多 $(1+1/n)/j+1/\sqrt n$，j 为相应指数。两点同时漏任一条件的并集界为
$$
2(1+1/n)^2(1/9+1/18+1/49)+2(m+1)/n
$$
其中 $m$ 为 F 的不同素因子数。分别用了可能的 3、其余 $6k+1$ 及 $C\ge7$。因 $m\le 1+\log_7 N<b+1$，$n\ge512$ 时此界小于一半。两点在同一根上按最小公倍数合并。每次三份 b 位随机字，越界直接失败，含 t 的定向时成功率大于 $1/64$，前提仍包括粗糙证书和终检数值条件。未知 z 的发现成本不在此界内。

**短关系的精确含义。** 在 $w^n=\sigma w$ 后，所有单项式 $w^a(\sigma w)^b$ 在同一个循环群内。相等关系由格 $a+bn\equiv0\bmod d$ 描述。这是 Eisenstein 整数评价核，指数 d，且欧几里得性给出主生成元。因而最短非零关系的范数 $a^2-ab+b^2$ 恰为 d。这个等价没有给出未知 d 时的快速最短向量算法。若只枚举 $|a|,|b|\le b_0^k$，其中 $b_0$ 为输入位长，最多 $(2b_0^k+1)^2$ 个不同元素。若只依据三次最小多项式排除低次碰撞，m 个一次因式组成的次数小于三的单项式也只有 $1+m+m(m+1)/2$ 项。在分裂素因子上最小次数还可能更低。指数个隐式项若能由新恒等式同时核验，以上计数不适用。

**研究对照。** [Roettger 与 Williams](https://www.fq.math.ca/Papers/59-3/roettger07022020rev.pdf) 讨论了用三次 Lucas 扩张及已知因子的充分判据。[Gao](https://www.math.clemson.edu/~sgao/papers/Gao99.pdf) 的构造利用扩张次数提供的多项式独立性，固定三次时不能直接移用随次数增长的收益。[Nir 2026](https://arxiv.org/abs/2605.09592) 和 [Harvey 与 Hittmeir](https://link.springer.com/article/10.1007/s40993-026-00824-0) 研究模整数大阶元素或得到因子等结果。即使按 $D^{1/2+o(1)}$ 的尺度估算，$D\asymp n^{2/3}$ 时仍随位长呈指数增长。其群和输出条件与本项目不同，不能作为本模型的下界。未主张各独立工具或组合是文献首创。

## 计时、回归与续算

- **生成**。全模数入口省去投影。X 只需 t，平移还需求单位逆和共轭商。联合方案另在约 2b 位模数上做 $(n+1)/H$ 次幂。部分分解需要提供 F 的分解及粗糙性证据，不能把 CRT 示例计为免费生成。
- **顶层**。二进制直接法计算 $X^n$ 有 $b-1$ 次环平方和 $\operatorname{popcount}(n)-1$ 次环乘。确定顶层后才可把该点的 n 次幂换成共轭。并未找到对任意环元素自动保证顶层的廉价公式。
- **阶与终检**。F 路线每个不同素因子一次降阶，另查 $w^F$，二幂粗糙性另用 k 次模 C 平方。若已验证顶层，可用 Eisenstein 理想 $(m,\omega-n)$ 的生成元 $\gamma$ 代替任何 $m\mid N$ 的判一幂。因为在 $\mathbb Z[\omega]/(n-\omega)\simeq\mathbb Z/N$ 中它生成 m 的倍数理想，故 $\gcd(\gamma(n),N)=m$。于是 $[\gamma]w=1$ 当且仅当 $w^m=1$，系数为 $O(\sqrt m)$，不必分解 m。求生成元和验证仍收费。二幂联合路线在 N 上可以复用 $z^{H/2}$ 得 $z^H$ 及 $z^{Hn/2}$。若 $H=2^k$，直算需 $k-1$ 次平方，再一次平方和一次 n 次幂。另计互素、平方检测、短商、编码和拒绝。
- **双栈**。若每次环平方完整弹出再压回两个 b 位坐标，单顶层至少 $4b(b-1)$ 步，已超过[上轮](E0a-cubic.md)那条 $\le3b^2/4$ 的合法路径。此结论限该排程。生成失败重试需按成功质量归一化，验证仍须覆盖所有短伪证。没有合格的整机上界或 Miller 比较。
- **有限计算**。脚本 [cubic_actual.py](../tools/e0a/cubic_actual.py) 在云端复核 12432 个非平凡轨道检查项和上面的回归。双模数样例按 $H=2^k,n=H((H-1)^2-j)-1,z=a^{(n+1)/H}\bmod N$ 重建，$(k,j,a,t)$ 依次为 $(18,1053,5,4),(40,6840,13,4),(72,10512,5,1)$。对应 n 为 54、120、216 位，N 为 108、240、432 位。搜索时的底数 2 预检没有进入充分条件。上轮 212 位 15 模数、1537 错误合并回归的重新运行与保存输出逐字一致。平方反例只声称拒绝省略排平方的通用未知阶规则，不声称通过双模数的全部额外测试。
- **下一步**。优先寻找允许 N 合成且能生成粗糙证书的结构，特别是只筛出一个足够大的有效块。另一个瓶颈是直接验证顶层 n 次幂。引入更多已知模数之前，先与已知 F 的短商门及上一轮的两判别式比较。

云端独立盘 ${WORKDIR}。report 仍因无 gh 失败，见 logs/report-actual。Lean 4.36.0，复跑命令如下。

~~~bash
cd ${WORKDIR}
root=${WORKDIR}/rootfs/opt
export PATH="$root/lean/bin:$PATH" LEAN_PATH="$PWD:$root/mathlib/lib" LEAN_NUM_THREADS=3
export TMPDIR="$PWD/tmp" TEMP="$PWD/tmp" TMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/cache" XDG_STATE_HOME="$PWD/state"
for m in CubicGate CubicActual CubicLink CubicFrob CubicSharp
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true tmp/hi/ActualAudit.lean
python3 -B cubic_gate.py
python3 -B cubic_actual.py
~~~

最后检查点为 checkpoints/ 下每个新增模块的同名 .sha256 和 .verified、actual.verified、cubic-actual.sha256，使用 sha256sum --quiet -c 逐一校验。日志 logs/strict-Cubic*、logs/replay-Cubic*、logs/axioms-actual、logs/cubic-actual、logs/gate-actual。四模块严格编译和重放、26 个定理的公理检查通过，仅依赖 propext、Classical.choice、Quot.sound 的子集。本轮沿用已核验的 CubicGate.olean，未整库重编。
