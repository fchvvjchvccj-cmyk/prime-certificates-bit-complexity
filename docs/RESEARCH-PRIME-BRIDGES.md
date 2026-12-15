# 素性竞速的可复用数学资产

2026-12-13 · 只讨论本地项目的 `L-prime-certificates-faster-uniform-bit-race`。**首选复用 Lucas 的幂差理想与共同素因子判据。** 它们能把“每个素因子上都通过”降到“有同一个素因子通过全部降阶”。在这个素因子上另证所有见证共用同一 Frobenius 方向后，才可用六次轨道和互补因子做终检。第 5 节给出具体做法。

## 已有数学资产

前两列是项目中已经存在的结论及出处，最后一列给出本次筛选出的用途。Lean 链接指向相应引理，表中不把跨模块组合视为已经形式化。

| 数学结果 | 在什么条件下可复用 | 对四条研究线的价值 |
| --- | --- | --- |
| [幂差主理想 `power`、`edge`](../lean/LucasIdeal.lean) | $u^M=v^M=1$，$(k,M)=1$ 时，$u^k-v^k$ 与 $u-v$ 互相整除。若 $M>0,w^M=1,i\ge j$，差 $w^i-w^j$ 可换成 $w^{\gcd(i-j,M)}-1$ | Lucas、统一制证可直接寻找已经算过的两项做降阶。奇阶可删共同二幂。未验顶层前不能删 |
| [幂差生成的幂等理想 `stable`](../lean/LucasCoordinate.lean) | $u^M=v^M=1$ 且正整数 $M$ 在环中可逆时，$\delta=u-v$ 满足 $\delta^2\mid\delta$，包括有幂零元的交换环 | 统一制证、E3 可从一个坐标积取共同素因子。`stable` 不限定三次环 |
| [一般整数标记 `squares`](../lean/LucasPivot.lean) | $n>1$，$b$ 位，$(\prod t_i)^{2^{\lceil\log_2 b\rceil}}\not\equiv0\bmod n$ 等价于某个 $p\mid n$ 同时不整除每个 $t_i$ | E0a、E3 的标记缺乏幂等性时仍能找同一个 $p$。如果后续需要所有 $p$，必须保留单位检查 |
| [联合阶与共同置换 `collective`、`aligned`](../research/uniform/lean/RaceHexOrbit.lean) | 同一 $p$ 和同一 Frobenius 方向上，已验各点的阶整除 $M$。每个 $\ell\mid M$ 有一个点经 $M/\ell$ 次幂后非一，联合阶即为 $M$ | 允许不同素数标签用不同底数，免去强制合成单个满阶点。不同 $p$ 之间仍不可拼接 |
| [二次根打包](#extra)与[混合七幂](../lean/LucasPi.lean) | E3 的 `direction`、`packed` 从范数、根比和两个半阶符号恢复同一根的阶。Lucas 用 $\pi\bar\pi=7-2(1+\sigma+\sigma^2)$ 在范数一部分恢复七部 | E0a 可利用原种子再取一位。Lucas 的三个局部符号可反向选择一个满阶分量 |
| [短关系 `three`、`short`](../research/uniform/lean/RaceHexAction.lean) 与 [`one`、`two`](../research/uniform/lean/RaceHexProjection.lean) | 要核实整数群环里的生成等式。$(M,6)=1$ 才有文中单投影的消去保证 | 统一制证可缩短验证指数，Lucas 可按同样方式检查是否丢失 2、3 主部。缩短外验不自动缩短生成 |
| [任意首一三次环无分母平方](../lean/LucasExactSquare.lean) | `exactFour` 在交换环成立，固定系数时用四个一般乘积。Shanks 参数随输入变时另有 `dynamicSix` | E0a 的三次环和 Lucas 实三次环都能用。动态系数乘法、模约化与寄存器须单列 |
| [三方向试减 `best`、`contract`](../research/uniform/lean/RaceHexShrink.lean) | Eisenstein 坐标取 $H=\max(\lvert a\rvert,\lvert b\rvert,\lvert a-b\rvert)$。满足可除条件并取范数合格的方向后，较大高度降至至多原来的 $2/3$ | 统一制证、E0a 可用固定线性比较排程三次符号与理想消元。互反律的符号修正仍要保留 |
| [未知阶格的适用判据](#blocks) | E0a 的 `HiddenCapture.catchUnknown` 要求已知容纳未知因子的倍数、其下界和同一个真因子的平移同余 | 四线都可先比较已知信息能否跨过格门槛，再决定是否值得继续分解 |
| [逐列融合 `compose`](../research/uniform/lean/RaceFeedFuse.lean) | 预处理按有限状态逐列产生下游第一趟真正需要的列，读写顺序相容 | E3、Lucas 可优先消去一次完整中间写回。若输出依赖尚未读到的高位，需缓冲或另付扫描 |

### 哪些已有结果可以直接否决一条路线

* **想用很少的幂同时区分大量素数标签。** [`LucasForest.forest`](../lean/LucasForest.lean) 表明，同一指数表 $V$ 用两项之差的加法阶逐一代表不同素数集 $P$ 时，必须 $|V|\ge |P|+1$。这是存取不同指数的计数限制，不能推成全机步数下界。正向基准用[已验收的补积树](worklog/2026-12-12-lucas-shared-powers.md)。
* **把投影长链从一端搬到另一端。** [`rational`](../research/uniform/lean/RaceCoupledRoots.lean) 给次数至多 $G$ 的非恒定有理生成和次数至多 $V$ 的非零标量验证多项式的成功数上界 $GV$。[`joint`](../research/uniform/lean/RaceHexBarrier.lean) 给完整互补格第一分圆分量的 $n-1\le36\cdot2^{g+v}$，其中 $2^g,2^v$ 分别控制生成、验证的系数绝对值。前者须排除生成像恒在验证簇内，后者须两侧都有非零第一分量。可优先寻找不满足这些前提的构造。
* **只提高不限时成功率。** [`cheap`](../research/uniform/lean/RaceCoupledBudget.lean) 给必要条件。若每路至少 $a\ge1$ 步，一次尝试平均费用小于预算 $U$ 乘以成功质量，则花费不超过 $U$ 的成功质量 $r$ 满足 $(U+1-a)r>1$。即使代数成功率很高，全部成功都在截止后就应停止这套排程。[整帧通信下界](worklog/2026-12-13-lucas-cut.md)还要求规范交付、固定帧宽等条件。
* **把几个局部通过拼成素性。** [`LucasJointFamily`](../lean/LucasJointFamily.lean) 中 $K=9t+4\ge13$ 的 $475+2^{8K}$ 能命中特定的模 7 和模 19 观察，仍被 17 整除。把它留作删减终检时的负对照。

## 四条研究线的接入顺序

以下各节中的新推论均为纸面论证，未新增 Lean 核验或运行数据。第 4 节的概率界另依赖统一制证第 26 轮的函数域计数。

| 接手方向 | 最先可做的改动 | 要保留的条件 |
| --- | --- | --- |
| 统一制证与验证 | [第 1 节](#hex)把六个终检方向减到三个。另有完全平方筛后的未知阶界 $D^5<n^6$ | 三个方向仍查全尺度。只知下界时要证明实际阶足够大 |
| E0a | [第 2 节](#extra)在原取样 $T=c^2+2$ 上把第二层已知因子 $F$ 换成 $2F$ | $4\mid n+1$，必须验证取样关系。第一层粗糙性仍要独立取得 |
| Lucas 共享幂 | [第 3 节](#lucas)从已验符号提取一个三次根，再选出满阶的单个迹 | 用起始迹取阶，用终端符号选分量。两者不能互换 |
| E3 合数拒绝 | [第 4 节](#couple)用一个随机字让二次和六次方向一致，分别在局部域证明 | 不能把合数上的 Jacobi 符号当作每个素因子的符号 |
| 四线共用 | [第 5 节](#blocks)按不同未知因子分别定格的平移整除次数 | 各项必须在同一个真因子上同时成立，模数重叠先去重 |

**本地依据。** 主仓为 [统一制证第 26 轮](worklog/2026-12-13-hex-orbit.md)（`R0227`）和 [Lucas 第 30 轮](worklog/2026-12-13-lucas-signed.md)（`R0228`）。下文用两个本地协作检出，其他机器可按提交和相对路径定位。

* E0a 位于 `./`。`R0058`、`R0045` 的 `docs/E0a-lattice.md` 第 6、7 节给出确定性格终检。`R0046` 的 `tools/e0a/Hidden*.lean` 与 `hidden_test.py`、`hidden_grid.py` 给出单迹和未知阶的两层条件，见 `R0094` 的 `docs/E0a-hidden.md`。
* E3 位于 `./`。`1661143`、`R0147` 的 `tools/e3/DuoXPack.lean` 与 `docs/E3-duox.md` 第 4 节给出二次根的方向和单余类终检。

<a id="hex"></a>

## 1. 先交换因子，再估计六次轨道的实际阶

设 $n>1$，$D$ 是正整数，$n^6\equiv1\pmod D$。若 $n$ 合成且某个素因子 $p$ 满足 $p\equiv n^j\pmod D$，则 $n/p\equiv n^{1-j}\pmod D$，指数按模 6 读取。消去 $p$ 合法，因为 $(n,D)=1$。下文允许余因子合成或含 $p$。

| 定向后的 $x,y$ 满足 $xy=n$，均大于 1 | 模 $D$ 的指数对 | 必有的整除 |
| --- | --- | --- |
| $x\equiv 1,\ y\equiv n$ | $(0,1)$ | $D\mid x-1$ |
| $x\equiv n^2,\ y\equiv n^5$ | $(2,5)$ | $D\mid x^3-1,\ D\mid x^2-y^2$ |
| $x\equiv n^4,\ y\equiv n^3$ | $(4,3)$ | $D\mid x^3-1,\ D\mid y^2-1$ |

**已知 $D$ 时。** 只排除 $1,n^2,n^4\bmod D$ 三类真因子即可。即使只给一个素因子的轨道也足够。保留 $1<x<n$ 的全尺度窗口，因为定向后的 $x$ 可能较大。在 [300 位样例的 windows](../tools/race_hex_fixture.py) 中，原排程六类各 30 窗，改后至多 90 窗。这里只数格调用上限，未测 LLL 交换次数或时间。要同步缩小 [Seal.pack](../research/uniform/lean/RaceHexProof.lean) 的量词，并用上表替换 [finish](../research/uniform/lean/RaceHexOrbit.lean) 的接线，不能向原六类接口只交三类。

**只知 $D$ 的下界时。** 再假定 $n$ 非平方，则上述合数必满足

$$
\boxed{D^5<n^6.}
$$

所以只需某一素因子上的真实联合阶 $D$ 满足轨道关系，且有可靠下界 $B\le D$、$B^5\ge n^6$，即可判素。[原来的 smallOrder](../research/uniform/lean/RaceHexUnknown.lean) 无须排除平方，使用最小素因子，充分门槛为 $n^{3/2}$。这里的 $D$ 不能换成一个只知道能消去所有见证的指数。

**证明。** 第一行 $D<n$。第三行 $D<x^3$ 且 $D<y^2$，前者平方、后者立方后相乘即可。第二行若 $x<y$ 也有这两个界。非平方排除了 $x=y$。剩下第二行 $x>y$。

此时 $xy^2\equiv1$ 且 $y^4\equiv x\pmod D$。若 $x\ge y^4$，则 $D\le xy^2-1<xy^2\le n^{6/5}$。否则定义三个正整数

$$
U=\frac{xy^2-1}{D},\qquad V=\frac{x^2-y^2}{D},\qquad
T=\frac{y^4-x}{D}.
$$

令 $K=U^2-VT$。直接清分母得到

$$
D^2K=x^3+y^6+1-3xy^2,\qquad
xK=UT+V^2,\qquad y^2K=T^2+UV .
$$

第二式说明 $K\ge1$，故 $U\ge2$。反设 $D^5\ge n^6$。由于 $U<xy^2/D,\ V<x^2/D$，

$$
\frac{x^3}{D^2}U^3<\frac{n^6}{D^5}\le1,\qquad
\frac{y^6}{D^2}V^3<\frac{n^6}{D^5}\le1 .
$$

因此 $1\le K<U^{-3}+V^{-3}\le 1/8+1$，只能 $K=V=1$。于是 $T=U^2-1$，$y^2=T^2+U$ 严格落在 $T^2$ 与 $(T+1)^2$ 之间，矛盾。

**指数的边界。** 任取素数 $r$，令 $n=r^5,\ D=r^6-1,\ p=r$。则 $n^6\equiv1,\ n^5\equiv p\pmod D$，且 $D/n^{6/5}\to1$。这是只保留轨道条件时的紧例，未构造能骗过完整制证机的输入。若不筛平方，则原来的 $n=r^2,D=r^3-1$ 仍会破坏新界。下一步若排除五次幂，还要分析 $x<y$ 及 $(4,3)$ 两支，不能仅凭紧例消失就降低指数。

<a id="extra"></a>

## 2. E0a 已有的单迹可以多取一位

设 $n+1=FC$，$F=2^s,\ s\ge2$，$C=2k+1$。沿用 E0a 的 $D_j$ 迹递推与 $W_k$ 检查。这里 $D_j$ 与第 1 节的模数无关。要求验证器自己从 $c$ 计算

$$
T=c^2+2,\qquad W_k(D_{F/2}(T))=0\pmod n .
$$

**推论。** 对每个素因子 $p\mid n$，有一个 $e=e_p>1,\ e\mid C$，使

$$
\boxed{p\equiv1\ \text{或}\ n\pmod{2Fe}.}
$$

这比单用 $p\equiv\pm1\bmod Fe$ 多一位。不同 $p$ 的 $e$ 可以不同。

**证明。** 在 $\overline{\mathbb F}_p$ 中取 $u^2-cu-1=0$，另一根 $v=-u^{-1}$。于是 $c=u-u^{-1}$，$T=u^2+u^{-2}$。将 E0a `HiddenOrder.traceOrder` 用于 $u^2$ 和 $u^{-2}$，得 $\operatorname{ord}(u^2)=Fe$。具体地，$z=(u^2)^{F/2}$ 满足 $z^C=-1$ 且 $z^2\ne1$，后者用到 $p\nmid C$，从而奇部 $e>1$。因 $Fe$ 偶，$\operatorname{ord}(u)=2Fe$。再由 $C/e$ 奇，

$$
u^{n+1}=(u^{Fe})^{C/e}=-1,\qquad u^n=v.
$$

Frobenius 把 $u$ 送到 $u$ 或 $v$。按 E3 `DualGate.classes` 的消去办法即得结论。若 $n$ 合成，第一种取 $x=p$，第二种取 $x=n/p$，均得到真因子 $x\equiv1\bmod 2Fe$。这里 $2Fe\mid n^2-1$，而 $2Fe\nmid n+1$，故不能原样套用需要整除 $n+1$ 的 `HiddenBridge.complementary`。

**对现有程序的具体影响。**

1. `hidden_test.py` 的大样例走 $c=7,T=51$。若验证端原来只收 $T$，改为收 $c$ 并重建 $T$，仍为一字。与已经按 $c$ 取样的程序相比，合格的随机字逐个不变，无需增加长幂。若原程序允许任意迹，则必须重算覆盖。
2. 第一层如能排除 $C$ 的所有 $r^{10}\le C^3$ 的素因子，便有 $e^{10}>C^3$。第二层在 `HiddenEnd.detect` 和格基中用 $2F$，检查 $2F\mid x-1$ 与 $\gcd((x-1)/(2F),C)^{10}>C^3$。原始分解、位长证明和第一层仍用 $F$。不要把 $n+1$ 改成 $2FC$。
3. 设 $x<U,\ y=n/x\le V$。只要 $(U-1)^{10}\le (2F)^{10}C^3$ 或 $(V+1)^{10}\le F^{10}C^3$ 即可跳窗。因为 $x\ge2Fe+1$，而 $y\equiv n\equiv Fe-1\bmod 2Fe$ 只给 $y\ge Fe-1$。`hidden_grid.py` 旧的两侧取最小值写法须拆开。

**手算检查。** $n=19,F=4,C=5,c=2$ 给 $T=6$，$D_2(T)\equiv15$，$W_2(15)=209$ 是 19 的倍数。此时 $e=5$，模数 40 下右侧方向是 19，写成 $-1$ 就会误拒。这个改进只增加常数因子，不能弥补固定正指数的缺口。

<a id="lucas"></a>

## 3. 用 Lucas 的终端符号选出一个满阶迹

沿用 [Lucas 第 30 轮第 3、4 节](worklog/2026-12-13-lucas-signed.md) 的完整检查，$n$ 与 14 互素，$n+1=2^s7^k m$，$m$ 奇，$s,k\ge1$，$L=2^s7^k$。在实三次代数

$$
R=(\mathbb Z/n)[t]/(t^3+t^2-2t-1),\quad
\sigma t=t^2-2,\quad \operatorname{Tr}=1+\sigma+\sigma^2
$$

中记起始迹为 $X_0$，终端迹为 $X$。通过 $X^2=t_j^2$ 和 $\operatorname{Tr}(X/t_j)=-1$ 后，令 $E=X/t_j$。这里 $t_j=\sigma^jt$ 为单位。$E$ 正是终端提升 $W$ 的七次幂对应的符号，依据是各分量 $W_i=e_i z^{\pm2^{i+j}}$。下述取根只用符号等式，取满阶迹另外需要原来的曲面、提升和递推条件。

### 3.1 一个可在合数环中直接计算的根

置 $P=(1+E)/2$。因为 $P^2=P$，且 $P+\sigma P+\sigma^2P=1$，任意两个不同旋转的乘积为零。例如 $P+\sigma P=1-\sigma^2P$ 也是幂等元，平方后消去得 $2P\sigma P=0$。故

$$
\lambda_P(a)=\operatorname{Tr}(Pa)
$$

是保单位的环同态。相乘时交叉项全消失，取迹确实落回基环，可在基底 $1,t,t^2$ 上直接用 $\operatorname{Tr}(1)=3,\operatorname{Tr}(t)=-1,\operatorname{Tr}(t^2)=5$。于是

$$
r=\lambda_P(t),\qquad r^3+r^2-2r-1=0\bmod n .
$$

这步不需要对 $n$ 分解或求平方根，含重素因子也成立。它从**已通过的末端**取回三次根；若要先得到根以缩短生成，仍需独立入口，不能循环调用。

### 3.2 先转回起始分量，再取负号

在局部提升上，$W=Y^{2^{s-1}\pi^{k-1}}$，$\pi=2-\sigma$，$\bar\pi=2-\sigma^2$。由范数一和 $\pi\bar\pi=7-2(1+\sigma+\sigma^2)$，

$$
E_0=\sigma^{2(k-1)}E=E^{\bar\pi^{k-1}}=Y^{L/2}.
$$

第一步用到符号上平方为一、取逆不变。定义

$$
P_0=(1+E_0)/2,\qquad P_-=\sigma P_0,\qquad
T_*=\operatorname{Tr}(P_- X_0).
$$

由于 $P_-P_0=0$，有 $P_-E_0=-P_-$。在每个局部几何纤维上，$P_-$ 只选择一个坐标，该坐标的 $L/2$ 次幂为 $-1$。再用原判据给出的逐分量完整七部，可知 $T_*=y+y^{-1}$，其中 $y$ 的阶恰为 $L$。选择 $\sigma^2P_0$ 可得另一个满阶迹。误用 $P_0$ 会选到正号，直接取终端迹则只见到至多 14 阶。

**怎样交给 E3。** 选择以下两种验证边界之一。

* 若保留签名链，验证器可从 $X_0,E$ 导出 $T_*$，无须为读取该分量重作一条七幂链。若还验得 $T_*=c^2+2$，则第 2 节的二次根证明直接给 $p\equiv1,n\bmod 2L$。此处取 $e=7^k$，只用 $L\mid n+1$ 与商为奇数。不能从合数上的满阶迹直接假定 $T_*-2$ 已有可用平方根。
* 若只交 $T_*$，外验要重新取得阶。用局部恒等式 $D_j(T_*)=y^j+y^{-j}$，验 $D_{L/2}(T_*)=-2$ 和 $\gcd(n,D_{L/14}(T_*)+2)=1$ 即可。第一条给完整二部及阶整除 $L$。若七部少一位，$y^{L/14}$ 的七次幂为 $-1$ 且平方为 1，只能为 $-1$，与第二条矛盾。计算可先求 $D_{L/14}$，再复用七倍迹多项式。传带只需一字，但标量长链可能比原三次环混合验证更深。

**首项对照。** 用 [lucas_pi_check.py](../tools/lucas_pi_check.py) 现有的六坐标对照，按 $k-1\bmod3$ 分三档，检查 $r$ 的三次式和两个所选迹的半阶、降阶条件。负对照用 $P_0$。另计保存或重建 $X_0$ 的空间和扫描，避免把一次代数取迹当作零费用。

<a id="couple"></a>

## 4. 一个随机字同时决定六次和二次方向

本节有两个独立用途。合数端只用恒等式对齐局部方向。素数端另外估计同一随机字的成功数量。

### 4.1 合数端不用猜哪两个方向能配对

设 $(n,6)=1$，$4\mid n+1$，沿用第 2 节的 $F,C$。取单位 $z$，根据其规范代表的奇偶选择

$$
t=\begin{cases}z^2&z\text{ 偶},\\1-z^2&z\text{ 奇},\end{cases}
\qquad c=2(z-z^{-1}),\qquad d=t^2-t+1 .
$$

所有结果按模 $n$ 读取。先验 $d$ 为单位。$t$ 给 [六次代数](../tools/race_hex.py)，$T=c^2+2$ 给第 2 节。关键等式为

$$
\boxed{c^2+4=4d/z^2.}
$$

对同一个素因子 $p\mid n$，六次 Frobenius 方向 $j$ 的奇偶满足 $(-1)^j=(d/p)$，见[第 26 轮第 2 节](worklog/2026-12-13-hex-orbit.md)。改用逆生成元不改奇偶。二次式 $X^2-cX-1$ 的判别式恰与 $d$ 同平方类，故 $j$ 偶时两根各自固定，奇时交换。

若六次局部见证给 $p\equiv n^j\bmod M$，$M\mid n^6-1$，并且第 2 节通过，则因 $n^2\equiv1\bmod 2Fe_p$，

$$
p\equiv n^j\bmod\operatorname{lcm}(M,2Fe_p).
$$

因此仍只需第 1 节的三个偶指数，两个模数无公共奇因子时也适用。若 $(M,2FC)=1$，可将 $2FM$ 和隐藏块 $e_p\mid C$ 交给第 5 节。一般只先取最小公倍数，不能重复计分。必须用产生六次余类的真实局部 Frobenius 下标。只存存在性结论 `InSix` 而丢掉下标来源，不能推出对齐。

**可直接推广的接口。** E3 改用一般的 $X^2-cX+A$ 时，只要 `DualGate.direction` 和满阶条件成立，且验证 $\Delta=c^2-4A=d w^2$、$w$ 为单位，方向论证仍成立。此推广没有沿用下节的取样概率。

### 4.2 素数端有条件的联合成功率

令 $n=p$ 为素数，$p+1=FC$，$4\mid F=2^s$，$C$ 奇且 $C\ge49$。取预先固定的 $M\mid p^6-1$，$(M,6)=1$。沿用第 26 轮第 6 节的两底数、正确投影和逐方向计数，记

$$
E=\left\lceil(17\sqrt p+3)2^{\omega(M)}\right\rceil .
$$

**条件推论。** 若 $E\le p/1000$ 且 $p\ge1024$，则均匀抽一个 $b$ 位字，$b$ 为 $p$ 的位长，越界或零拒绝，上述六次联合满阶与第 2 节单迹同时通过的概率大于 $1/100$。第 26 轮给出 $b\ge524289$ 的保守充分条件。此概率不包含取得 $M$、粗糙性证明、格终检或任何截止条件。

**计数。** 第 26 轮的好参数集合 $G$ 满足

$$
|G|\ge\frac{(p-1)\prod_{\ell\mid M,\ \ell\ \mathrm{prime}}(1-\ell^{-2})-E}{3}
\ge\frac{7(p-1)}{24}-\frac E3 .
$$

最后一步把坏事件的倒平方和放宽到全部奇数 $j\ge5$ 的 $\sum 1/(j^2-1)=1/8$。这里必须保留原计数式中的乘积，直接代入对所有 $M$ 的 $6/\pi^2$ 会损失过多。

对每个 $t\in G$，$d$ 为非平方，因而 $t\ne0,1$。只要 $t,1-t$ 中有一个是平方，就至少有一个输入字产生它，因为一对相反的非零根恰好一奇一偶。两者同为非平方的 $t$ 共 $(p+1)/4$ 个。写 $\chi$ 为二次特征，在 $t\ne0,1$ 上展开 $(1-\chi(t))(1-\chi(1-t))/4$ 即得。交叉项之和为 $-\chi(-1)=1$，可用换元 $t/(1-t)$，这里 $p\equiv3\bmod4$。

留下的字均有 $u^p=-u^{-1}$。所以 $(u^2)^{(p+1)/2}=-1$，只有 $u^F=-1$ 时会缺少非平凡奇部。具体地，令 $w=u^F$，则 $w^C=-1$，当 $w\ne-1$ 时由 $w^k(w+1)W_k(w+w^{-1})=w^C+1$ 得到单迹通过。$u^F=-1$ 至多有 $F$ 个根，按二次共轭两两成对，故至多 $F/2$ 个坏 $c$。每个 $c$ 由 $2z^2-cz-2=0$ 至多损失两个字。于是好字数至少为

$$
\frac{p-13}{24}-\frac E3-F
\ \ge\ \frac{p-13}{24}-\frac p{3000}-\frac{p+1}{49}
\ >\ \frac p{50}.
$$

用 $2^b<2p$ 得结论。整个扣除按集合大小进行，没有使用两个分支独立的假设。

**实验分界。** 小素数可分开统计好 $t$、可取到的 $t$、对应的 $z$ 和 $u^F=-1$ 的损失。先核对每个局部方向与判别式，再比较同一输入下两条链的乘法、模逆和扫描费用。若只能在素数端对齐，不能作 E3 的可靠拒绝依据。

<a id="blocks"></a>

## 5. 最值得直接移植的组合

### 5.1 从一份非零坐标积取得全部降阶

**适用场合。** 第 26 轮 `Seal.localQ` 要求每个素因子上都有局部见证，第 1 节的终检只需其中一个。利用这点，可以把 [Lucas 第 26 轮的坐标法](worklog/2026-12-12-lucas-shared-powers.md) 从三次环移到六次环，无须计算六次范数。下文给一向充分检验。

设 $n>1$，$A$ 是模 $n$ 上有固定基的有限自由交换代数，$M>0$，$(M,n)=1$。先在原环验有限族中所有 $Y_i^M=1$。取 $M$ 的完整素因子表，对每个不同的素因子 $\ell$ 考察

$$
\delta_{\ell,i}=Y_i^{M/\ell}-1 .
$$

遍历 $i$ 和基坐标，取第一项模 $n$ 非零的坐标 $a_\ell$，若不存在则该支失败。为取得共同素因子，验

$$
\boxed{\prod_{\ell\mid M,\ \ell\ {\rm prime}}a_\ell\ne0\bmod n.}
$$

**共同素因子与联合阶。** 取某个 $p^\nu\parallel n$ 使该积模 $p^\nu$ 非零。对这个相同的 $p$，每个被选的差在 $A/p^\nu A$ 都非零。若其中一个差 $\delta$ 在 $A/pA$ 为零，则它属于 $pA/p^\nu A$，故 $\delta^\nu=0$。另一方面，[`stable`](../lean/LucasCoordinate.lean) 给出 $\delta^2\mid\delta$，因为两项都是 $M$ 次单位根且 $M$ 可逆。迭代得 $\delta^\nu\mid\delta$，矛盾。因此对每个素因子 $\ell\mid M$，都有某个 $\bar Y_i\in(A/pA)^\times$ 满足 $\bar Y_i^{M/\ell}\ne1$。由 [`collective`](../research/uniform/lean/RaceHexOrbit.lean) 知这些见证的阶的最小公倍数恰为 $M$。即使被选坐标模 $p$ 为零，整个差向量仍模 $p$ 非零。

**接入六次轨道的额外条件。** 另验 $n^6\equiv1\pmod M$ 和 $Y_i^n=\sigma(Y_i)$，其中 $\sigma$ 是 $A$ 的代数自同态。在上述同一个 $p$ 上，还须证明

$$
\exists j\in\{0,\ldots,5\}\quad\forall i,\qquad
\bar Y_i^p=\bar\sigma^{\,j}(\bar Y_i).
$$

这里 $\bar\sigma$ 为模 $p$ 的诱导映射。迭代顶层关系得 $\bar\sigma^{\,j}(\bar Y_i)=\bar Y_i^{n^j}$，所以每个见证的阶都整除 $p-n^j$。取最小公倍数即得 $p\equiv n^j\pmod M$，此时可用第 1 节。共同方向是 [`aligned` 的 `fr` 前提](../research/uniform/lean/RaceHexOrbit.lean)，对应 [`View.shared`](../research/uniform/lean/RaceHexProof.lean)。

[第 26 轮第 1 节](worklog/2026-12-13-hex-orbit.md)对其构造的六次循环代数，在 $\gcd(n,6(t^2-t+1))=1$ 且 $\sigma$ 取生成元 $\gamma$ 或 $\gamma^{-1}$ 时给出了这一前提的纸面证明。模每个 $p\mid n$，六个不同的几何根被 $\sigma$ 循环置换，Frobenius 与该六循环交换，故是它的某个幂。由无重根性，等式在整个约化代数上成立。指数可随 $p$ 变化，同一 $p$ 上的全部见证共用一个指数。

**为什么值得用。** 素数输入时，只要每个标签有一项差非零，就能选到坐标，非零坐标积也必非零。其余检查保持不变时，改用坐标积保留了素数端原来的数学成功集合。合数输入时允许放弃部分路径，但通过者必有一个共同素因子。用短指数表示降阶时，需先用 [`drop`](../research/uniform/lean/RaceHexProjection.lean) 等价还原，或证明分母是单位且被读的向量是单位倍的差。顶层、单位、分解完整性、乘积归约和最终约数排除仍需计费。

**四个反例检查。**

| 输入 | 能看出的错误 |
| --- | --- |
| $n=15$，标记为 3 与 5 | 两项各自非零，其乘积为零。分项检查会拼接不同素因子 |
| $n=9$，任意标记 3 | 模 9 非零，模唯一素因子为零。没有 `stable` 的前提时用 `LucasPivot.squares` |
| $n=35,M=2,Y=6$，差为 5 | $Y^2=1$，$Y^{35}=Y$。共同素因子可以取 7，不能取 5。已知余类 1 的终检必须捕获真因子 7 |
| $n=77,M=4$，取 $A=(\mathbb Z/77\mathbb Z)[t]/(t^2+1)$，$Y=t$，$\sigma=\mathrm{id}$ | $Y^4=1$，$Y^{77}=Y$，唯一降阶差为 $-2$，坐标积非零。但 $7,11$ 均模 4 余 3，所有 $77^j$ 模 4 余 1。共同素因子和联合阶不能推出轨道同余 |

$n=35$ 的例子解释了为何该方法不能直接实现原来要求全因子的 `Seal`。若其他模块还需要全因子性质，保留原有逐标签联合 GCD，或另证该模块也只需要同一个 $p$。$n=77$ 的例子说明换用一般代数时必须独立核对共同方向。

### 5.2 决定哪些未知阶值得继续追

E0a `R0094` 的 `docs/E0a-hidden.md` 第 1、2 节已有多块公式。假定同一个真因子 $x$ 满足

$$
F_0\prod_i e_i\mid x-a,\qquad e_i\mid C_i,\quad 1\le B_i\le e_i,
\qquad \gcd(n,F_0\prod_i C_i)=1 .
$$

略去 $C_i=1$。设 $f=\log_n F_0,\ c_i=\log_n C_i,\ \beta_i=\log_n B_i$。固定块数时，先看渐近充分条件

$$
f+\sum_i\frac{\beta_i^2}{c_i}>\frac14+\epsilon
$$

是否留有固定正余量。具体窗口仍要按原文整数式检查维数、舍入和高度。第 4 节若 $(M,2FC)=1$，取 $F_0=2FM$，$a$ 分别取 $1,n^2,n^4$。**不可只把 $a$ 对 $F_0$ 取余再拿去做未知阶格**，因为被减掉的量未必被 $e_i$ 整除。可保留原整数，或按 $F_0\prod C_i$ 化简。

**从公式提取的选择规则。** 若两块已证明可以相乘，把它们合并为一个未知块会损失

$$
\frac{\beta_1^2}{c_1}+\frac{\beta_2^2}{c_2}
-\frac{(\beta_1+\beta_2)^2}{c_1+c_2}
=\frac{c_1c_2}{c_1+c_2}
\left(\frac{\beta_1}{c_1}-\frac{\beta_2}{c_2}\right)^2.
$$

因此优先拆开已知比例不同的块。比例相同时主项无损，可尝试合并来减少元数据。例取 $f=1/5,c_1=c_2=2/5,\beta_1=3/20,\beta_2=1/100$，分开时左端为 $0.2565$，合并后为 $0.232$，恰好跨过 $1/4$。这是参数例，未声称项目已有满足这些条件的全域制证器。

**验证顺序。** 先查是否有共同素因子，再查整除的是乘积还是仅最小公倍数，最后核对下界。若 $F_0=e=C=3,x=4,a=1$，两个 3 各自整除 $x-a$，却不能记作 9。只有实际阶的数值下界而没有 $C_i$ 时，回到第 1 节。只有便宜的小素数表时，还会遇到[第 26 轮第 7 节的光滑部限制](worklog/2026-12-13-hex-orbit.md)。

## 6. 在 EF65 的三成门槛下把大标签拆小

2026-12-14 核对[研究台主分支快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/PrimeCertificates)和协作分支 EF63–65。以下为据此推导的纸笔结果，未做 Lean 联合核验。与[统一制证第 31 轮第 3 节](worklog/2026-12-14-interval-order.md)相比，换了所覆盖的素数集合，省去匿名块 B，把最大试除标签从 $X^{0.321}$ 降到 $X^{0.055}$。仍需指数级搜索，覆盖常数可能很小。

### 6.1 六个标签和一个投影值

记 $X=2^{b-1}$，$X\le n<2X$。从 $(X^{0.051},X^{0.055}]$ 中选六个互异的素数 $q\mid n-1$，令 $A$ 为其积，$C=(n-1)/A=R+AT$，$0\le R<A$。验证器须重验素性、区间、互异性和整除。只需另送一个 $y\bmod n$，验

$$
y^A=1,\qquad W=\prod_{q\mid A,\ q\ {\rm prime}}(y^{A/q}-1)\ne0\pmod n.
$$

**合数端。** 取一个 $l^e\parallel n$ 使 $W$ 在模 $l^e$ 下非零。每个 $u=y^{A/q}$ 都满足 $u^q=1$。若 $u=1\bmod l$，则几何和模 $l$ 等于非零的 $q$，在模 $l^e$ 下可逆，故 $u=1\bmod l^e$，矛盾。于是同一 $l$ 上 $y$ 的阶恰为 $A$，有 $A\mid l-1$。允许 $n$ 有重复素因子。

若 $n$ 合成，$l,n/l$ 均为 $1\bmod A$，写成 $1+Ai,1+Aj$，得到 $i+j=R+Ak$ 和 $ij+k=T$，其中 $i,j>0,k\ge0$。由于 $X^{0.306}<A\le X^{0.330}$，充分大时 $A^3<n$，且 $T^3\le(n-1)^3/A^6\le A^4$。这就是 [EF64 的 ordered 与 excludes](../BitRace/Replay/StretchPairedCubic.lean) 和 [EF65 的 generated](../BitRace/Replay/StretchPairedConvergent.lean) 所需条件。必须再完整排除 Found，包括早期二次方程、至多一个三次窗口及其整数恢复检查。不能把 $y$ 直接填入 [EF63 的 Rows](../BitRace/Replay/StretchPairedInterval.lean)，因为其中降阶指数是 $(n-1)/q$，且 $C$ 可能与 $A$ 不互素。这里从因子对接入，有限输入显式检查 $A\ge64,T^3\le A^4$。

### 6.2 正比例和固定底数

一般取固定 $k$ 及 $0<\alpha<\beta$，满足 $3/10<k\alpha<k\beta<1/3$。记 $a(p)$ 为 $(X^\alpha,X^\beta]$ 中整除 $p-1$ 的不同素数个数。在区间内所有素数 $p$ 上有

$$
\mathbb E\binom{a(p)}k=\frac{\log^k(\beta/\alpha)}{k!}+o(1).
$$

展开为无序的 $k$ 元素集，每个乘积模数只出现一次，均小于 $X^{1/3}$。对 $p\equiv1\bmod A$ 在区间两端用[经典 Bombieri–Vinogradov 定理](https://personal.science.psu.edu/rcv4/Bombieri.pdf)求和，主项为 $\sum_A1/\varphi(A)$。由 [Mertens 估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/Goldbach/Mertens1874ThreePrimeTheorems.lean)，单标签权重之和趋于 $\log(\beta/\alpha)$，重复对角因 $\sum_{q>X^\alpha}1/(q-1)^2=o(1)$ 可去。研究台的 [BV 文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/Goldbach/BombieriVinogradov1965PrimesApLevelHalf.lean#L47-L62) 调用了 GRH 路线，此处纸笔推导用经典无条件版本。

充分大时 $a(p)\le\lfloor1/\alpha\rfloor$，故可选块的比例下极限至少为 $\log^k(\beta/\alpha)/(k!\binom{\lfloor1/\alpha\rfloor}{k})>0$。六标签例分母可用 $6!\binom{19}6$。直接逐个试除并剥去重数，选前六个不同的合格素数即可，无须枚举六元组。

**固定底数。** [RankThree 的指数盒计数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/Goldbach/HeathBrown1986ArtinThreePrimesPrimitiveRootV2/RankThree.lean#L138-L202) 和 [Gupta–Murty 的四维版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/Goldbach/GuptaMurty1984ArtinPrimitiveRootFiniteSet.lean#L425-L438) 可以推广。取前 $r$ 个素数为底，要求 $(1-\alpha)(1+1/r)<1$。若某个标签 $q$ 对所有底都失效，则它们都被 $d=(p-1)/q\le 2X^{1-\alpha}$ 次幂送到 1。取 $K=\lfloor(2X^{1-\alpha})^{1/r}\rfloor+1$，指数盒 $[0,K)^r$ 的乘积模 $p$ 至多有 $d$ 个值。碰撞给出非零差向量，正负部分对应两个不同整数，其差有 $O_r(K)$ 位。向量有 $O_r(K^r)$ 个，每个差至多有 $O_r(K/\log X)$ 个区间内素因子。所以所有坏素数共

$$
O_r(X^{(1-\alpha)(1+1/r)}/\log X)=o(X/\log X).
$$

这个界已同时覆盖所有标签，无须再乘标签数。原来的单个 $q>X^{0.320}$ 只要 2、3、5 三个底，六标签取 $r=19$。对每个 $q$ 找一个 $b_q$ 使 $z_q=b_q^{(p-1)/q}\ne1$，则 $z_q$ 阶恰为 $q$，各阶互素，取 $y=\prod_q z_q$ 即可。生成器先试单底投影 $y=b^C$ 也可，失败时再分开取底。上述存在性只用于素数端。外验无须信任底数来源。

### 6.3 最大标签与覆盖率的取舍

设 $\theta=3/10$，$P_X(\varepsilon)$ 为区间内素数中 $p-1$ 有一个至少 $X^\theta$ 的因子、其素因子都不超过 $Y=X^\varepsilon$ 的比例。先令 $X\to\infty$，再令 $\varepsilon\downarrow0$。无论取比例的上极限或下极限 $P(\varepsilon)$，均有

$$
\log P(\varepsilon)=-(\theta+o(1))\varepsilon^{-1}\log(1/\varepsilon).
$$

**下界。** 令 $L=\log(1/\varepsilon)$，$\beta=\varepsilon,\ \alpha=\varepsilon(1-1/L),\ k=\lfloor\theta/\alpha\rfloor+1$。充分小的固定 $\varepsilon$ 满足第 6.2 节的条件。代入该节下界，$\log(\beta/\alpha)\asymp1/L$，$k!\binom{\lfloor1/\alpha\rfloor}k\le(1/\alpha)^k$，$k\sim\theta/\varepsilon$，得到所需下界。固定底数个数随 $\varepsilon$ 改变。

**上界。** 从可用因子逐个乘入素因子，计入重数，首次超过或达到门槛时得到 $X^\theta\le D\le X^{\theta+\varepsilon}$。取 $\lambda=L-\log L$，$s=\lambda/\log Y$，定义乘法函数 $w(1)=1,\ w(q^a)=q^{as}-q^{(a-1)s}$。由非负性和 $\sum_{d\mid D}w(d)=D^s$，对所有 $d\mid p-1$、$d\le X^{\theta+\varepsilon}$、素因子至多 $Y$ 的权求和即可控制命中事件。用 [Brun–Titchmarsh 不等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/Goldbach/MontgomeryVaughan1973BrunTitchmarshExplicit.lean) 和素数定理，命中 $d$ 的概率为 $O(1/\varphi(d))$。扩大为欧拉积后

$$
P_X(\varepsilon)\ll e^{-\theta\lambda/\varepsilon}
\prod_{q\le Y,\ q\ {\rm prime}}\left(1+\frac{q^s-1}{(q-1)(1-q^{s-1})}\right).
$$

固定 $\varepsilon$ 后 $X$ 充分大时 $s\le1/2$。乘积的对数至多 $O(s e^\lambda\sum_{q\le Y,\ q\ {\rm prime}}\log q/q)=O(\lambda e^\lambda)=O(1/\varepsilon)$，即得上界。由单调性，若最大标签是 $X^{o(1)}$，这类已知块的覆盖比例必趋零。此限制只针对靠这些小素因子凑足三成的正侧方案，未排除廉价提取大因子或用其他方式认证隐藏阶。

**费用边界。它计的是加法链。研究台的[打包幂实现](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/Packed.lean#L48-L54) 仍逐位平方。六标签选择、多个底数的投影、自验、辅助素性和三次整数终检均须另计。没有得到连续模平方跨层算法或冻结双栈时间上界。

## 7. E3 第 38 轮压力点的系数约束

2026-12-14。按[第 37 轮第 3 节的局部赋值定义](E3-orbit-grid.md)，重新检查[第 38 轮第 6 节的压力点](E3-apex.md)。**纸笔结论**为在该点的尺度和高度下，每个固定正次数 $q$ 都满足

$$
\limsup_{P\to\infty}\Lambda_C/q\le45/8=7-11/8.
$$

因此指定的 $\Lambda_C/q\to7$ 不可实现，包含此前留下的 $q=16,20,24$。更一般地，第 7.4 节在该组尺度下对所有高度和固定双次数给出严格正的第二层投影余量。尚未覆盖整个 $1/7$ 区域。下文没有用两条短向量独立的假设，也没有将同一次赋值在两个格中重复扣除。

检索线索是研究台平面雅可比目录的 [Laurent 代换逐项追踪](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ec92f7e1052357d77ba003164a2644d51e150ad8/lean/Conjectures/PlanarJacobian/LaurentWindowSubstitution.lean#L55-L80) 和[支撑集的系数约束](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ec92f7e1052357d77ba003164a2644d51e150ad8/lean/Conjectures/PlanarJacobian/BranchCoefficientEncoding.lean#L46-L75)。下列分母和整除估计为本次推导，未做 Lean 核验。

### 7.1 在最大 Y 次数处保留一整行

设 $P=2^j,\ C=1+Pt>0$，故 $(P,C)=1$。令 $E=1+Px,\ Y=1+Py$，$Q=\sum_{i=0}^q b_i(x)y^i\in\mathbb Z[x,y]$，$b_q\ne0$，双次数有固定上界。沿输入序列取

$$
c=\log_P C\to6,\qquad u\to2/5,\qquad w\to1/10,\qquad
H_Q=\log_P\max_{a,i}|[x^a]b_i|P^{ua+wi}\le q+o(1).
$$

对 $\pi\mid C$，令 $\alpha_\pi$ 为将 $E=C(1+CZ)/Y$ 代入 Q 后所有 $Y,Z$ 的 Laurent 系数的最小 $\pi$ 进赋值。记 $\Lambda_C=\sum_{\pi\mid C}\alpha_\pi\log_P\pi$，均只对不同素数求和。固定次数下取子列即可固定下文的整数指标。

取 $\eta=\max_{b_i\ne0}(i-\operatorname{ord}_E b_i)$。由最高行和加权多项式乘积高度，

$$
q+o(1)\ge (q-\eta)7/5+q/10,\qquad \eta\ge5q/14.
$$

乘积高度在固定次数下只差 $o(1)$，因为缩放变量并把两个因子的最大系数分别归一后，乘积范数在紧集上有正下界。$E$ 本原，所以除尽整除的 E 幂后仍是整系数。

仅在 $i-\operatorname{ord}_E b_i=\eta$ 时写 $b_i=E^{i-\eta}d_i$，定义

$$
f_i=(C/P)^i d_i(-1/P),\qquad F(T)=\sum f_iT^i.
$$

其余 $f_i=0$。记最小和最大非零下标为 $I,J$，故 $\eta\le I\le J\le q$。设 $h=\operatorname{ord}_{T=1}F$，$g_h=[V^h]F(1+V)\ne0$。在 $E=CT/Y$ 下，$[Y^\eta]Q=(CT)^{-\eta}F(T)$，因为展开 $(Y-1)^i$ 时只有最高次项能到达这一行。令 $T=1+CZ$，把该行乘以 $C^\eta T^\eta$ 并取 $Z^h$，得到

$$
\nu_\pi(g_h)\ge\alpha_\pi+(\eta-h)\nu_\pi(C).
\tag{1}
$$

这一行同时记录了 $E=0$ 的首多项式和 $E=C(1+CZ)/Y$ 的局部信息。$F(T)$ 就是第 38 轮的首多项式 $H(CT/P)$。

### 7.2 从相反方向计算同一个非零系数

设 $\operatorname{den}_P(z)$ 是使 $P^D z$ 为整数的最小非负整数 D，这里 $z\in\mathbb Z[1/P]$。对每个非零项，定义 $K=q+7\eta/5$，乘积高度给出 $d_i$ 在尺度 $P^u$ 下的高度至多 $K-3i/2+o(1)$。整系数保证 $u\deg d_i$ 不超过此高度，故

$$
\log_P|f_i|\le K+7i/2+o(1),\qquad
\operatorname{den}_P(f_i)\le i+\deg d_i\le 5K/2-11i/4+o(1).
\tag{2}
$$

普通绝对值上界随 i 增大，分母上界随 i 减小。关键是在同一个 $g_h$ 上同时使用两种表示，

$$
g_h=\sum_{i\ge I+h}\binom{i-I}{h}f_i
=(-1)^h\sum_{i\le J-h}\binom{J-i}{h}f_i .
\tag{3}
$$

第一式由 $T^{-I}F(T)$ 在 1 处取第 h 个 Taylor 系数得到。第二式对 $T^J F(1/T)$ 做同样的事，因 $1/T-1=-(T-1)/T$，首项多出 $(-1)^h$。两式也适用于 $h=0$。第一式是高下标系数的整数线性组合，分母只需取其中最大的 P 幂。第二式只使用低下标系数，固定次数下二项式常数在高度中贡献 $o(1)$。因此

$$
\operatorname{den}_P(g_h)\le 5K/2-11(I+h)/4+o(1),\quad
\log_P|g_h|\le K+7(J-h)/2+o(1).
\tag{4}
$$

### 7.3 对总赋值的限制

用 (1) 和 (4) 比较非零整数 $P^{\operatorname{den}_P(g_h)}g_h$ 的绝对值和素因子贡献。清分母不改变任何 $\pi\mid C$ 处的赋值。即使 (1) 在某些素数处右端为负，求和仍给下界。按子列极限书写，

$$
\begin{aligned}
\Lambda_C+6(\eta-h)&\le K+7(J-h)/2+5K/2-11(I+h)/4,\\
\Lambda_C&\le7q-\tfrac{77}{20}\eta-\tfrac14 h
\le\tfrac{45}{8}q .
\end{aligned}
$$

第二行用 $J\le q,\ I\ge\eta,\ \eta\ge5q/14$。没有要求 C 平方自由，也不需要原报告依赖取等的重数下界。若 Q 因自换根按平方记账，直接对该平方使用相同的加权高度与次数。

**一般参数下的估计。** 令 $u>0,w\ge0,c,H_Q$ 表示相应极限，$K=H_Q+(1+u)\eta,\ a=(1+w)/u,\ d=c-2-u-w$。假定 $\eta\ge0$，例如 E 不整除 Q。式 (2) 的两项上界分别换成 $K+di$ 和 $K/u-ai$。同样从两个方向估计可得

$$
\Lambda_C\le(1+1/u)K+\max(dI,d(J-h))-a(I+h)-c(\eta-h).
\tag{5}
$$

当 $d\ge0,\ c-a-d\le0$ 时可省去 h 项，取 $I\ge\eta,\ J\le q$ 得

$$
\Lambda_C\le(1+1/u)H_Q+dq+(2+u-c-w/u)\eta,\qquad
\eta\ge\max\left(0,q-\frac{H_Q-wq}{1+u}\right).
\tag{6}
$$

### 7.4 代回第二层投影，解除对高度和次数比的限制

先固定第 38 轮压力点的极限尺度 $(c,u,w)=(6,2/5,1/10)$，允许 $p=\deg_x Q$ 和高度变化。设 $q>0$，取无纯 x 因子的整系数 Q，故 E 不整除 Q。此时 $d=7/2,\ c-a-d=-1/4$，(6) 给出

$$
\Lambda_C\le\frac72 H_Q+\frac72 q-\frac{77}{20}\max\left(0,\frac{3q/2-H_Q}{7/5}\right)
=\min\left(\frac{25}{4}H_Q-\frac58q,\ \frac72H_Q+\frac72q\right).
$$

在[第 37 轮的矩形投影公式](E3-orbit-grid.md)取 $(z,T)=(13/4,1)$，满足 $z>T,\ 0<T<2$。代入得到

$$
\begin{aligned}
\Gamma_C
&=z(H_Q-pu-qw)-(quz^2+pw)/2+T(1+u)(p+qz)-cqT^2/4-\Lambda_C(T/2+T^2/8)\\
&=\frac{13}{4}H_Q+\frac p{20}+\frac{49}{80}q-\frac58\Lambda_C\\
&\ge\frac p{20}+\frac3{160}q>0 .
\end{aligned}
$$

最后一步可直接在两个仿射上界的交点 $H_Q=3q/2$ 取值。左侧区间的余量下界斜率为 $-21/32$，右侧为 $17/16$，故交点给全局最小值。在原压力点 $p=5q/2,H_Q=q$，相同参数给出更强的 $\Gamma_C/q\ge151/320$。固定次数下高度若沿子列趋于无穷，可直接用原来的 $\Lambda_C\le2(p+H_Q)+o(1)$，余量随高度趋于无穷。

**适用边界。** 以上为第二层投影主项的纸笔估计，沿用 E3 对饱和子格、加权体积和消元的论证。第一层若输出 U，仍须先按第 38 轮第 3 节得到过真点的 Q，去掉纯 x 内容，处理退化情形。严格正余量在邻域内连续保留。尚未完成其余尺度的完整覆盖、有限尺寸格构造或整机时限证明，不能据此宣布全局指数达到 $1/7$。

## 8. 七个公开仓库与素性竞速的四个难点

2026-12-14。以下将外部源码与本次纸笔推导分开。只读了仓库目录和相关文件，两个大仓库的递归目录有截断，部分请求限流。下文没有运行外部代码，也没有完成 Lean 重放。优先看 8.1 的精确截断归约和 8.2 的偶数窗口。

### 8.1 统一制证：即使 A 是完整二部，精确截断仍可编码分解

Left to Solve 的[阶乘查询](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H1.R1.H1.lean)用素数整除阶乘把奇数的小因子检测转成互素性问题。[二分控制器](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H3.lean)和[逐因子输出](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H4.lean)分别假定比较器或因子子程序可用。[DeepMind 的总命题](https://github.com/google-deepmind/formal-conjectures/blob/1cb942dd555764d5e0f3e6c52f8fe9410107b3c8/FormalConjectures/Wikipedia/IntegerFactorization.lean)仍列为开放问题。

**本次归约。** [第三十一轮第 1 节](worklog/2026-12-14-interval-order.md)并不能自由指定阶乘上限。给定奇数 $M\ge9$ 和 $2\le k\le\lfloor\sqrt M\rfloor$，取不小于 $4M\lceil\sqrt M\rceil$ 的最小二幂 A。令 v 为满足 $Mv<A$ 的最大正奇数，故 $v\ge3$。置

$$
R=Mv,\qquad T=M\lceil kv/2\rceil,\qquad C=AT+R,\qquad n=1+AC.
$$

C 为奇数，A 恰为 $n-1$ 的完整二部，$M\mid C$，且 $R=1+((C-1)\bmod A)$。因此

$$
K=\left\lfloor\frac{2(C-R)}{AR}\right\rfloor
=\left\lfloor\frac{2\lceil kv/2\rceil}{v}\right\rfloor=k.
$$

余量至多 $1/v$。若程序输出 $J=\gcd(C,K!)$，则 $\gcd(M,J)=\gcd(M,k!)$。若输出 $B=C/J$，一次精确除法即可恢复 J。换成 $\gcd(C,\operatorname{lcm}(1,\ldots,K))$ 也保留相同的素因子检测能力。

* 对 $M=pq$，$p\le q$ 为奇素数，取 $k=\lfloor\sqrt M\rfloor$。若 $p<q$，只命中 p。若 $p=q$，$p!$ 中恰有一份 p。两种情形一次查询都返回可提取的 p。
* 一般奇数可二分首个非互素阈值，找不到则 M 为素数。递归除去最小素因子即可。这里说的是多项式时间归约，没有把逐次调用的开销算成一次。
* $2T<(k+1)R$，故 $C<((k+1)A/2+1)A\le kA^2$。于是 $n-1<kA^3\le A^{10/3}$，输入位长只放大常数倍。即便限定 $A\ge(n-1)^{3/10}$，归约仍成立。取最大 k 时，$R>A-2M$，$A=\Theta(M^{3/2})$，$n=\Theta(M^5)$，恰在该指数尺度。

**适用边界。** 这是对所有合法算术输入精确输出 J 或 B 的限制，不保证构造的 n 为素数、通过前置检查或必须走到此分支。任意覆盖集合、只判真假、只处理 $K\le b$ 的实现都不在结论内。它不证明分解困难。建议优先研究直接排除全部短阶的验证器，避免强制恢复精确 J。

### 8.2 E0a：单迹方向将终检缩成偶数窗口

Left to Solve 的 [Proth 证明](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/proofs/ProthPrime.proth_primality_criterion.lean)从每个奇素因子的二部同余转到最小因子界。下面改用本文第 2 节的两个方向和[第三十一轮第 2 节](worklog/2026-12-14-interval-order.md#2-精确中心和匿名块)的乘积窗口，不能把 Proth 的正方向直接用于负方向。

设 $n+1=FC$，$F=2^s\ge4$，C 奇。第 2 节的单迹检查通过，若合成则可定向成 $x y=n$，$x\equiv1\bmod 2Fe$，$y\equiv n\bmod 2Fe$，其中某个奇数 $e>1$ 整除 C。写 $x=1+Fi,\ y=Fj-1$，则 $2e\mid i$，$j\equiv C\bmod 2e$。所以 i 偶、j 奇、$e\mid j$。只用同一处局部阶。取已证下界 $1\le H\le e$，默认 $H=3$。

令 $D=ij$。由 $i\ge2H,\ j\ge H$ 及 $C=FD+j-i$ 得

$$
H-D/H\le C-FD\le D/(2H)-2H.
$$

故只需检查

$$
\boxed{\quad D\in2\mathbb Z,\quad
\max\left(2H^2,\left\lceil\frac{2HC+4H^2}{2FH+1}\right\rceil\right)
\le D\le\left\lfloor\frac{HC-H^2}{FH-1}\right\rfloor .\quad}
$$

另有 $2e^2\mid D$。每个候选必须使 $(C-FD)^2+4D=(i+j)^2$，恢复正整数 i、j 后核对乘积。可先用 $\gcd(C,D/2)>1$ 筛选。偶数步长和单侧下界均不增加长幂。仅有 $p\equiv\pm1\bmod Fe$ 时不得套用。

**手算对照。** $n=419,F=4,C=105,H=3$。旧通用窗口为 $24\ldots29$。新下端为 $\lceil666/25\rceil=27$，上端为 $\lfloor306/11\rfloor=27$，没有偶数。单迹可取 $c=2$。为独立核对样例，试除至 19 知 419 为素数，判别式 8 为非平方，故 $u^{420}=-1$，$u^4+u^{-4}=34\ne-2$，按第 4 节的恒等式可得 $W_{52}(34)=0$。试除只用于对照。边界 $803=73\cdot11$ 给 $F=4,C=201,i=18,j=3,D=54$，恰达上端，不能改成严格不等式。此例只检查整数窗口。改进常数，不改变一般指数。

### 8.3 Lucas：交付可读任意散布的标准位也有通信限制

[Lean Eval 的整数乘法目标](https://github.com/leanprover/lean-eval/blob/063acb7e9c63ae1c1a6b40fcecd58c5406796994/LeanEval/ModelTheory/IntegerMultiplication.lean)写的是多栈 TM2 的渐近单乘命题，末尾为占位证明。上面 H4 的调用者与子程序分栈模拟可参考其状态保持证明，不能把额外栈直接换成冻结双栈。

**另一个纸笔推论。** 保留 [Lucas 第三十七轮第 6 节](worklog/2026-12-14-lucas-quart.md) 的算术路径、切口和重放假设，将每个域值的“高 k 位”换成“标准代表的任意 k 个不同二进制位”。位号可随可重放的记录变化，必须连同候选位值一起由同一记录列出。仅有固定数位重排仍会得到 $\Omega(b^3/(f+1))$。以下补上散布位所需的傅里叶估计，参考 [Bourgain 对指定二进制位的处理](https://arxiv.org/abs/1105.3895)。

设 $2^{b-1}\le p<2^b=N$，g 为指定 k 位的指示函数。归一化离散傅里叶系数取求和后除以群大小。在模 N 下，

$$
\|\widehat g\|_1
=2^{-k}\sum_{t=0}^{N-1}\prod_{j\ \mathrm{自由}}|\cos(\pi 2^j t/N)|
\le [C_0(1+b/(k+1))]^{k+1}.
$$

证明时从最低的数位 j 起，依次对频率 t 的最高未定比特求和。固定数位贡献 2，抵消前因子。连续自由段长 l 时，后续因子与这 l 个频率比特无关。段内乘积为 $2^{-l}|\sum_{a<2^l}\exp(2\pi i a x)|$，其中 x 遍历平移后的 $2^l$ 点等距网格。按到最近整数的距离排序，用 $\min(1,1/(2^{l+1}\|x\|))$ 求和得 $O(1+l)$。至多 $k+1$ 段，补空段后用算术几何平均。将模 N 的每个字符限制到 $0,\ldots,p-1$，同一几何和估计给模 p 傅里叶一范数 $O(1+\log p)$，故总界只多此因子，记新上界为 L。

每个指示函数在模 p 上均值至多 $2^{1-k}$。原报告同一组 s 个独立有理函数、高度 $D\le2^{b/8}$，逐非零频率用同一 Bombieri–Weil 界，联合质量至多

$$
2^{s(1-k)}+O_s(D L^s/\sqrt p+sD/p).
$$

取固定 $s>R_0+2$，$k=\lfloor\epsilon b\rfloor$。有 $\log_2 L=O(\epsilon b\log(1/\epsilon))+O(\log b)$。取充分小的固定正 $\epsilon$，乘原来的 $2^{(R_0+1)k+O_s(\log b)}$ 个重放候选后两项仍指数小。其余分组和趟数收费不变。此结论不覆盖任意编码、不可重放的位址、线性长度全段融合或固定种子的生成器，也没有提供更快的平方算法。

### 8.4 E3：什么时候能数候选

P vs NP 仓库的 [bezout_box](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Gct/Helpers/BezoutBox.lean) 和 [weighted_bezout_of](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Gct/Helpers/WeightedBezout.lean) 可前后衔接。两个复多项式取正整数权 a、b 和相应加权次数 $D_1,D_2$，则雅可比行列式非零的不同公共点数至多 $D_1D_2/(ab)$。这可检查第二关系生成后的简单候选数量，不能生成第二关系。若两式都含同一曲线 Q，在 Q 上两梯度都正比于 $\nabla Q$，恰好全被定理排除。第 7 节的局部赋值工作仍要继续。

**其余检索。** [Open Problems Lab 的半素数排除](https://github.com/BrettKnox/open-problems-lab/blob/04ef51fe64bbdd85a40c7105cf0ea46a3bee80af/OpenProblemsLab/LehmerTotient.lean)需要 $\varphi(n)\mid n-1$，局部阶条件不足。[Equational Theories 的证书检查器](https://github.com/teorth/equational_theories/blob/6f6814bdea928079dafad061ee84ca65c7746791/equational_theories/EndToEnd/Certificate.lean)可借鉴其先搜后核模式，给 $C_{49}$ 搜索单独保存每个剪枝的证据，仍需证明剪枝完备性。[Math-Challenge 的哥德巴赫文件](https://github.com/lixiang90/math-challenge-millennium/blob/34dab7c7f3bb0405d0092118bde9e14f10861cdd/generated/goldbach_conjecture/Challenge.lean)为题面占位。

## 9. 四组交接与统一制证第 32 轮

2026-12-14 · [第 31 轮原报告](worklog/2026-12-14-interval-order.md) · [冻结命题副本](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace.lean)。这一节补充原资料，供第 32 轮引用。第 9.4 节的条件判据有 Lean 证明，其他新增推导待独立复核，尚无联合程序与全程时钟。

### 9.1 资料从哪里来，接下来用在哪里

沿用四组评估会话的分工。下表按原优先级排列。

| 研究线 | 当前依据 | 待验证的下一步 |
| --- | --- | --- |
| Lucas | [第 37 轮](worklog/2026-12-14-lucas-quart.md)双迹和变号下降，[第 38 轮](worklog/2026-12-14-lucas-blend.md)混频、拼接及整段计算，本篇第 8.3 节的分散数位 | $C_j(t)=D_j(2t)/2$，$r=t^2,s=r^2$，$C_9=t((16s-18r)^2+108s-120r+9)$ 的恒等式与迭代已核验。$9+2a$ 的最优性为纸笔。$C_{49}$ 有理费用仍在 17 至 18。四次族要排除 $H=24$。整段算法按余因子位长计费，大素数上仍是三次。 |
| 统一制证 | [第 29 轮](worklog/2026-12-14-duo-order.md)重叠分块、[第 30 轮](worklog/2026-12-14-square-order.md)平方恢复、[第 31 轮](worklog/2026-12-14-interval-order.md)公开余数和整除查询提取 | 用第 9.2 节的双侧见证尝试认证未知阶。把发现分块、证明下界和生成见证分别计费。 |
| E0a | [新八次族](E0a-star.md)区分单方向 Lean 定理与三迹纸笔证明。本篇第 8.2 节保留 419、803 两个边界 | 原 $A=6,20$ 同向线性进位、削减辅助认证。结合 [Saouter 判据](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/EmberEdisonNumberTheory/SaouterPrimalityCriterion.lean)和变号下降。不能把单迹多得的一位用于仅知两个可能符号的输入。 |
| E3 | [第 38 轮](E3-apex.md)的结构指数 $6392/42139$，本篇第 7 节双向系数估计 | 在 $(c,u,w)=(6,2/5,1/10)$，指定高度的 $\Lambda_C/q\le45/8$，推广给 $\Gamma_C\ge p/20+3q/160$。优先覆盖相邻尺度和第二独立关系，保留[网格传播和插值](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/Criterion.lean)线索。尚未全域达到 $1/7$。 |

**原始资料索引**

- 研究台跨库检索对应本篇第 6、7 节。除指数盒与 Laurent 代换，保留[共享底数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/PrimeCertificates/PocklingtonSharedBaseTail.lean)、[加法链倍增](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/PrimeCertificateComplexity/AdditionChainDoubling.lean)和[通用挠点区分](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0aa5d5457c01606ef633f924d2a417294bf1eb97/lean/Conjectures/PrimeCertificates/LowerGenericTorsionSeparation.lean)。加法链长度不能替代逐位时钟。
- 七库检索对应第 8 节。保留 Left to Solve、DeepMind、Lean Eval、Open Goat、Open Problems Lab、Equational Theories、Math-Challenge 的源码链接与缺口。第 9.5 节补回上次评估中只存在于聊天的两条加强。
- OpenAI 手稿检索见[完整笔记](worklog/2026-12-14-openai-order.md)。109/379 是乘法及条件下界的线索，384 与 JMV 用于条件性短种子，011 用于前驱分布，029/021 用于分块筛与 Jacobsthal，142 假定已知素域。第 29 轮的 $8/\pi^2-o(1)$ 依赖相应假设及筛选，事件是联合生成。第 31 轮 [Key](../research/uniform/lean/RaceIntervalKey.lean) 已去掉旧的 $I\mid J$ 前提。不能把 011 的单侧分布当成两侧独立。
- 本地资产提炼见数学资产库、[同一局部见证](assets/LOCAL-WITNESSES.md)、最优核验点、重合筛。整数分组研究见整数误差与强制出现、双端极值。先查逐素数赋值和端点，不能预设所有因子分配连续可达。
- E 拆题和历史汇总用于找来源。群友新增进度只跟踪 研究版，见第 9.6 节。

### 9.2 一份原始随机字同时为两侧提供见证

**问题。** 第 31 轮说明怎样使用已知块。这里先把「给定块后取得见证」和「怎样发现这些块」拆开。只用一个 $b$ 位公平字，两个投影都从同一个二次非剩余数产生，无需两侧独立性或 GRH。随机字是全宽的，不能替代第 29 轮的短字结论。

**构造。** 素数端令 $p>3$，$N_-=p-1,N_+=p+1$。对每侧选 $P_\pm\mid N_\pm$ 和待查块 $B\mid P_\pm,\ B>1$，允许合数、重复和重叠。取一个均匀字，模 $p$ 得 $t$。顺序考察 $t,\ldots,t+L-1$，$1\le L\le p$。取第一个 Legendre 符号为 $-1$ 的 $d$，找不到就失败。实际输入 $n$ 用 Jacobi 做候选筛，非单位分母要失败或给出真因子。设

$$
u=\frac{1+\sqrt d}{1-\sqrt d},\qquad v=u+u^{-1}=\frac{2(1+d)}{1-d},
\qquad a=d^{N_-/P_-},\qquad h=D_{N_+/P_+}(v).
$$

$D_0=2,D_1=X,D_{j+2}=XD_{j+1}-D_j$。在素域上 $u^p=u^{-1}$。程序用 $v$ 算迹，不需要构造平方根。验证器重验 $a^{P_-}=1,\ D_{P_+}(h)=2$ 以及所有标记

$$
a^{P_-/B}-1,\qquad D_{P_+/B}(h)-2
$$

的总积非零模 $n$。缺一侧可用 $P=1$ 和对应的平凡顶值。验证时可以只收两个投影值，前提是块能重建或另有已核验载荷。

**合数端。** $n>1$ 为奇数，必须验证 $P_\pm\mid n\pm1$ 和 $B\mid P_\pm$。选同一个 $\ell^e\parallel n$ 使总积非零。若某正侧标记在模 $\ell$ 消失，则几何和在该处为单位 $B$，顶式使标记模 $\ell^e$ 消失。负侧设 $w=D_{P_+/B}(h)$，用 $D_B(w)-2=(w-2)Q_B(w)$ 且 $Q_B(2)=B^2$，由递推或形式求导得到。因 $\ell\nmid B$，同样矛盾。于是同一 $\ell$ 上两个阶 $E_\pm\mid P_\pm$ 满足

$$
E_-\mid\ell-1,\qquad E_+\mid\ell-1\ \text{或}\ E_+\mid\ell+1,\qquad B\nmid I_\pm=P_\pm/E_\pm.
$$

这里 $E_+$ 取 $Z^2-hZ+1$ 任一根的阶，Frobenius 保持或交换二根，$D_j(h)=2$ 等价于根的 $j$ 次幂为一。重复根同样成立。以上不需要相信生成器选了非剩余数。若 $n$ 合成，交换互补因子后必有 $1<x<n,\ x\mid n,\ x\equiv1\bmod\operatorname{lcm}(E_-,E_+)$。因为 $\ell$ 或与 $1$ 同余，或与 $n$ 同余，且 $n$ 在该模数下可逆。

**无完整支撑时能保留什么。** 若某侧 $\prod B_i\mid P$，则 $e_i=B_i/\gcd(B_i,I)>1$ 且 $\prod e_i\mid E$。对任意素数，记 $m_i$ 为各块赋值、$j$ 为 $I$ 的赋值，则 $\sum(m_i-j)_+\le(\sum m_i-j)_+\le v(E)$。合并两侧奇块时互素。若两侧都含 2，只能按已证最小公倍数合并。对于已证所有素因子至少为 $H_i$ 的块，有 $e_i\ge H_i$。这正是第 5.2 节需要的载体与下界。没有下界时不能把 $B_i$ 整块算入。

**逐素数成功率。** 暂时固定标签。令 $S$ 为两侧各自去重后的 $\sum 1/B$ 之和。对于非剩余数 $d$，正侧失败至多有 $(p-1)/B$ 个 $d$。负侧失败表示 $u^{(p+1)/B}=1$。映射 $d\mapsto v$ 单射，每个失败的 $d$ 至少对应两个不同的逆根（$u\ne\pm1$），故坏 $d$ 至多 $(p+1)/(2B)$ 个。即使把两者都放宽到 $(p+1)/B$，所有位移因标签失败而可能损失的起点也至多 $L(p+1)S$。

令 $\chi$ 为二次特征，两个不同位置同时为非剩余的起点数为

$$
\frac{p-3+\chi(c)+\chi(-c)}4\le\frac{p-1}4,\qquad c\ne0
$$

其中 $c$ 为位置差。展开指示函数时要扣除两个零点，交叉和 $\sum_t\chi(t(t+c))=-1$，可由 $t/(t+c)$ 换元得到。若 $Z$ 为窗口里非剩余数个数，均匀起点下 $\mathbb E Z=L(p-1)/(2p)$ 且 $\mathbb E Z^2\le L(L+1)(p-1)/(4p)$。由 Cauchy 不等式，无可选点的起点至多 $(p+L)/(L+1)$ 个。

设至多有 $\delta p$ 个坏起点，$\delta\le1$。原始 $b$ 位字每个剩余类至多两个原像，重复项总量 $2^b-p$。因此原始失败概率至多

$$
\frac{\min(2\delta p,\delta p+2^b-p)}{2^b}
\le\frac{2\delta}{1+\delta}.
$$

- $L=2$ 时按上面的精确交数，无可选点恰有 $(p+2+\chi(-1))/4$ 个。可取 $\delta=\min(1,(p+3)/(4p)+2(p+1)S/p)$。若 $S=o(1)$，原始成功质量至少 $3/5-o(1)$。只对选中的一个 $d$ 做两侧投影。
- 一般可取 $\delta=\min(1,(p+L)/(p(L+1))+L(p+1)S/p)$。$L$ 增长且 $LS=o(1)$ 时成功质量趋于一。按只看 Jacobi 的前缀尾和，素数端平均检查 $O(\log(L+1))$ 次，最坏 $L$ 次。成功率不含选块失败、时限超支或未完成终检。

**选字后再选块。** 取 $Y=\lfloor b/(\log b)^2\rfloor,\ J_0=\operatorname{lcm}(1,\dots,Y)$。在两侧完整群里分别取 $d,u$ 的指标 $I_-^*,I_+^*$。若某个指标不整除 $J_0$，必有素数 $r$ 的首个超过 $Y$ 的幂 $r^a$ 同时整除指标与相应群阶。将这些幂全部作为上面计数中的坏事件。每侧的倒数和为 $O(\log\log b/\log b)$。其中 $r\le Y$ 用 $\pi(Y)/Y$，$Y<r\le b$ 用素数倒数和，$r>b$ 用不同素因子个数至多 $(b+1)/\log_2 b$。取 $L\asymp\sqrt{\log b/\log\log b}$，原始失败概率为 $O(\sqrt{\log\log b/\log b})$。取整可用二进位长的有理比较实现。

因此一份全宽字以趋一概率同时支持两侧所有 $B\mid N_\pm,\ B\nmid J_0$，允许事后选择。投影后 $I_\pm=\gcd(I_\pm^*,P_\pm)$，所以结论保留。$J_0$ 和坏事件表只用于分析。**合数端没有获得 $I_\pm\mid J_0$ 的证明。** 这里省掉的是对两个独立随机字的需求，投影长链、Jacobi、求逆与验证仍收费。

### 9.3 同一搜索上限下的双侧六标签基准

保留第 6 节的单侧基准和原会话的七标签改进。再给一个能检验第 9.2 节的双侧基准。所有指数区间均表示 $(X^\alpha,X^\beta]$，$X=2^{b-1}$。计数对象为 $[X,2X)$ 内的全部素数，分母不预筛。

| 可选标签 | $k$ | $(\alpha,\beta)$ | 全部选中后的模数 | 确定性终检 |
| --- | ---: | --- | --- | --- |
| 仅 $p-1$ | 6 | $(.051,.055)$ | $X^{.306}<A\le X^{.330}$ | 第 6 节 EF65 |
| 仅 $p-1$ | 7 | $(.043,.055)$ | $X^{.301}<A\le X^{.385}$ | EF65 不要求 $A^3<n$，指数盒取 23 个底 |
| $p-1$ 或 $p+1$ | 6 | $(.042,.055)$ | $X^{.252}<M\le X^{.330}$ | 混合方向用指定余类约数算法 |

第三行选六个**不同的奇素数**，按其整除的一侧乘成 $P_-,P_+$，空积取 1，$M=P_-P_+$。实际验证重查各素数、互异性和所属侧。第 9.2 节逐素数标签使 $E_\pm=P_\pm$。合成必有一个真因子 $x\equiv1\bmod M$。对充分大的 $X$，$M>n^{.251}$。可用[指定余类约数构造](https://dominoweb.draco.res.ibm.com/reports/rc23466.pdf)或 [E0a 固定维格](E0a-lattice.md)。若只搜索至 $\sqrt n$，必须同时查 $1,n\bmod M$ 两类，再验真因子。混合时通常 $M\nmid n\pm1$，不可将其代入 EF65。有限输入先检查门槛，没达到时此分支不能接受。

**计数。** 令 $a(p)$ 为区间内可选标签数，$s=1$ 表示单侧，$s=2$ 表示双侧，$\lambda=s\log(\beta/\alpha)$。对于 $j=k,k+1$，

$$
\mathbb E\binom{a(p)}j=\frac{\lambda^j}{j!}+o(1).
$$

每组奇素数的乘积至多为 $X^{.440}$，按 CRT 有 $s^j$ 个不同的既约类。对每个模数只取有界多个类，[Bombieri–Vinogradov 定理](https://personal.science.psu.edu/rcv4/Bombieri.pdf)处理总误差，去对角与第 6.2 节相同。这里不假设前驱、后继独立。逐个非负整数 $a$ 有

$$
\binom ak-k\binom a{k+1}\le {\bf1}_{a\ge k}\le\binom ak.
$$

在 $a=k,k+1$ 左边均为一，$a\ge k+2$ 时非正。故比例下极限至少为 $\lambda^k(1-k\lambda/(k+1))/k!$，上极限至多为 $\lambda^k/k!$。代入前两行即保留原对话的六、七标签估计。

第三行 $\lambda=2\log(55/42)$。用 $x=13/97$ 和 $4x<\lambda<4x/(1-x^2)$ 得 $.535<\lambda<.55$，于是下极限

$$
\ge \frac{\lambda^6}{720}(1-6\lambda/7)
> \frac{(.535)^6}{720}(1-6\cdot.55/7)>\frac1{60000}.
$$

这是**输入满足选块条件**的保守下界。给定合格块后 $S\le 6X^{-.042}$，才有第 9.2 节的单次成功率。此比较改变了标签区间、允许两侧以及终检方法，只固定最大搜索指数。逐项试除到 $X^{.055}$ 对位长仍是指数成本。第 6.3 节的小标签限制也不能靠两侧消除。若只靠 $X^{o(1)}$ 以下的素因子凑出 $X^{.252}$，至少一侧须贡献 $X^{.126}$。对两侧分别应用同样的上界并取并集，覆盖比例仍趋于零。

### 9.4 负侧可用四个二次方程和至多一个三次方程

这一推导借鉴 [EF64](../BitRace/Replay/StretchPairedCubic.lean) 和 [EF65 的 generated](../BitRace/Replay/StretchPairedConvergent.lean)。原源码的正侧定理没有覆盖下面的负号。

设 $n+1=AC,\ C=R+AT,\ 0\le R<A,\ A\ge2^{18},\ T^3\le A^4$。例如 $A^{10}\ge(n+1)^3$ 足以保证最后一个条件。假设已有同一素因子 $\ell\equiv\pm1\bmod A$ 的证据。合成时交换因子可写成

$$
n=(1+Ai)(Aj-1),\quad i,j>0,\qquad j-i=R+Ak,\quad ij+k=T,\quad k\in\mathbb Z.
$$

当 $k=-2,-1,0,1$，逐个解 $i^2+(R+Ak)i+k-T=0$，保留正整数 $i,j$ 并复核原式。$i=j$ 位于 $R=k=0$，无需假定 $n+1$ 非平方。

**两个方向共用一套近似。** 置 $D=\lceil\sqrt[3]A\rceil$。若 $k\ge2$ 取 $z=i$，若 $k\le-3$ 取 $z=-j$。两种选择都满足

$$
T=z^2+(R+Ak)z+k,\qquad 0<|z|\le D/2,\qquad |k|\le D+1.
$$

正向 $T\ge k(A-1)i$。负向置 $h=-k-1\ge2$，则 $T=j^2+(A-R)j-1+h(Aj-1)\ge h(A-1)j$。又 $T/(A-1)\le\sqrt[3]A+\sqrt[3]A/(A-1)<\sqrt[3]A+1$，故两个整数乘积 $ki$ 或 $hj$ 都不超过 $D$。

取 $1\le Q\le2D,\ e=QR-AU,\ |e|\le A/(2D+1)$，由连分数选择器以参数 $2D$ 给出。置 $M=z(U+Qk)$，则

$$
AM-QT=-Qz^2-ez-Qk,\qquad
Qz^3+ez^2+(AM-QT-U)z+M=0.
$$

**怎样知道 M。** 令 $W=2D(D+1)$，公开区间为

$$
-\frac{QD^2}{4}-\frac A4-W
\ \le AM-QT\le\
\begin{cases}
 A/4+W&QD^2\le A,\\
 A/16+W&QD^2>A.
\end{cases}
$$

下界与第一种上界由 $|ez|<A/4,\ |Qk|\le W$ 得到。第二种上界用 $-Qz^2-ez\le e^2/(4Q)<A/16$。由 $D\ge64,\ D^3\le9A/8$ 得 $2W<A/12$。第一种宽度至多 $3A/4+2W$，第二种至多 $(9/16+1/4+1/16)A+2W$，都严格小于 $A$。所以把上下界加 $QT$ 再除以 $A$，分别向上和向下取整，只可能留下一个整数 $M$。全部比较可清分母。

**反向核验。** 求该三次式全部有符号整数根。丢弃 $z=0$，要求 $z\mid M$ 和 $Q\mid M/z-U$，还原 $k=(M/z-U)/Q$。正根须有 $k\ge2$，取 $i=z,j=z+R+Ak$。负根须有 $k\le-3$，取 $j=-z,i=-z-R-Ak$。复查正性、真因子与乘积。上游阶证据成立时，穷尽无解才推出素性。可分别对 $z$ 和 $-z$ 用整数根隔离，不能沿用正根筛而漏掉负根。

两组符号对照取 $R=0,Q=1,U=e=0$。$(i,j)=(1,3A+1)$ 给 $k=3,T=3A+4,z=1$，$(i,j)=(3A+1,1)$ 给 $k=-3,T=3A-2,z=-1$。两者 $M=3$，方程分别为 $z^3-4z+3=0$ 和 $z^3+2z+3=0$。这两个构造用于检查整数恢复，不保证通过上游阶门。该方法减少了需要求解的方程数量，仍要计入求根、精确除法和寻找 $A$ 的开销。

**形式化范围。** [RaceBridgeBand](../research/uniform/lean/RaceBridgeBand.lean) 的 `capture`、`unique` 证明覆盖与唯一性。[RaceBridgeSigned](../research/uniform/lean/RaceBridgeSigned.lean) 的 `BitRace.Bridge.criterion` 证明整数解与命中条件等价，`prime_iff` 在尺度、近似、分解式和一个指定方向素因子的前提下证明素性等价于无命中。近似的产生、找齐整数根的程序、上游阶见证到该素因子的连接和双栈时钟仍需另证。

### 9.5 七库检索后的两条补充

**只返回真假也有困难。** 延续第 8.1 节。设有一个对每个合法构造都正确的多项式时间算法，只返回 $\gcd(C,K!)=1$ 的真假。下述纸笔归约拟由第 32 轮独立检查，输入不承诺 $n$ 素。

给定奇半素数 $M=pq,\ p\le q$，$v=M^2$，$A$ 是不小于 $2M^3$ 的最小二幂。测试 $2\le k\le\lfloor\sqrt M\rfloor$ 时等概率取整数 $kv/2\le t<(k+1)v/2$。取

$$
C=M(v+At),\qquad n=1+AC,\qquad R=Mv<A.
$$

$C$ 奇，$A$ 是完整二部，$K=\lfloor2t/v\rfloor=k$。并且 $n-1\le kA^3\le A^{10/3}$。若 $p\le k$，一定不互素。否则只要 $v+At$ 避开所有不超过 $k$ 的素因子就能收到互素回答。

为统一估计后者，可筛掉小于 $z=\lfloor\sqrt M\rfloor+1$ 的所有奇素数。对每个奇平方自由数 $d$ 恰有一个坏剩余类，计数误差至多 1。取筛水平 $D=M^{3/2}$，$\log D/\log z\to3$，一维[线性筛下界，式 5.114、5.117](https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf#page=108)的主项 $\gg M^2/\log M$，总余项 $O(D)$。于是单次得到互素回答的概率 $\gg1/\log M$。每次比较重新抽样 $O(\log^2 M)$ 次，任一次互素就判 $p>k$。从已知 $p>1$ 与 $p\le\lfloor\sqrt M\rfloor$ 二分，逐步按历史条件取并界。试除复核最终因子，失败时增加重复次数重来，即给出零误判的期望多项式时间分解。该推导没有排除仅覆盖合数相容阶商的算法，也没有给出分解复杂度下界。

**奇异孤立点也可计数。** 延续第 8.4 节。两个非常数复多项式若无公共曲线，公共点集 $S$ 有限。选复数 $c,d$ 分别避开这些点的横、纵坐标。代入 $x=X^a+c,\ y=Y^b+d$ 后每点恰有 $ab$ 个不同原像，故新公共点仍有限。用实际次数齐次化不会添一条公共无穷远直线，次数分别至多为加权次数 $D_1,D_2$。由[平面 Bézout 定理](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/fulton-curves.pdf#page=65)得 $ab|S|\le D_1D_2$，允许雅可比为零。E3 仍须先证明不存在公共曲线或单独处理该分量。

### 9.6 群友协作分支的可用范围

本轮核对至 [R0229 的进展记录](worklog/2026-12-14-dot-ef-progress.md)。沿用第 31 轮的 EF54 基线。

- EF55 至 EF59 改善相邻候选、单字成功质量和 Euler、Carmichael 相关余量。核对支持条件后再移植。EF60 至 EF62 从给定布局执行。EF63 的原始支撑行要按 $N/q$ 阅读，改为投影 $P/q$ 需另证。
- EF64、EF65 提供正侧三次终检。EF66 和 R0230 的根隔离、批处理仍应核查输入条件及单数位假设。
- `R0231`、`R0232`、`R0229` 只提交进展文档。报告中的冷启动和封口模块未在该树独立重放。若每次尝试冷启动费 $H_0$，核平均费 $\bar K$ 已含首停及失败，成功质量 $\rho>0$，且成功时两栈恰为约定的两个字布局，则成功封口含首停花 $7b+3$，净增 $7b+2$。独立重试总期望是 $(H_0+\bar K+\rho(7b+2))/\rho$。若还要携带标签或第三字段，应重新核算重建、写带和拒绝费用。

### 9.7 给第 32 轮的待核验构造与复现位置

**把阶商分成两段。** 设 $n=AC+\varepsilon,\ \varepsilon=\pm1,\ A\ge4$。若合数分解给出 $x=1+Ai,\ y=\varepsilon+Aj,\ f\mid i,j,\ f\mid C$，取任意公开整数 $H\ge1$。令 $\mathcal D_H$ 为[第 31 轮第 2 节](worklog/2026-12-14-interval-order.md)的完整整数窗口。考虑

$$
J_s=\gcd(C,(H-1)!),\quad J_l=\gcd(C,\prod_{D\in\mathcal D_H}D),\quad
J_H=\operatorname{lcm}(J_s,J_l).
$$

$f<H$ 时 $f\mid J_s$。否则 $D=ij$ 在窗口内，$f^2\mid D$，所以 $f\mid J_l$。因此 $f\mid J_H\mid C$。不同阈值所得 $J_H$ 还能取最大公约数。若合并后 $J_H=C$，分别查 $AJ_s,AJ_l$，要求同一局部阶均不整除，也可能保留可用输入。公开取 $H$ 约为 $\sqrt{1+n/A^3}$，直接滚动乘积处理的因子总数为 $O(1+\sqrt{n/A^3})$。尚未证明总费用优势，且 $A$ 小时仍呈指数增长。

**去掉完整支撑的切入点。** 若仅知 $E\mid AC$，令 $g=\gcd(A,E),\ d=A/g,\ f=E/g$。则 $(f,d)=1,\ f\mid C$。给定某个可能的 $d$，用 $g,dC$ 代替 $A,C$ 算窗口，两个最大公约数仍可对原 $C$ 取。要使其成为算法，应从公开输入压缩可能的 $d$、证明覆盖、处理 $g<4$ 和无效指数，不能假定知道实际阶。第 31 轮提取定理是检验这种压缩是否暗含因子发现的标准。

**已有核验。** 2026-12-14，源码以本地 `R0233` 为编辑基线，新增文件版本按云端清单中的源码散列识别。云端独立盘工作目录 `${WORKDIR}`。Lean 4.36.0，`LEAN_NUM_THREADS=1`，在 `src` 依次对 `RaceBridgeBand`、`RaceBridgeSigned` 使用 `nice -n 15 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../build/$m.olean $m.lean` 和 `nice -n 15 leanchecker -v $m`。`LEAN_PATH` 用工作目录的 `build` 及 `${WORKDIR}/rootfs/opt/mathlib/lib`。两次编译和重放已通过，三项公理检查只有标准公理。最终已校验清单在该目录的 `checkpoints/band01.sha256`、`checkpoints/signed02.sha256`，可在该目录运行 `sha256sum -c checkpoints/band01.sha256 checkpoints/signed02.sha256`。未提交母题，未新增样例回归。

### 9.8 第 32 轮核对结果

见[完整推导与复现](worklog/2026-12-14-sieve-order.md)。第 9.5 节的布尔归约成立，适用于所有合法输入上的精确互素判定。第 9.7 节的分段覆盖已在 [RaceSieve](../research/uniform/lean/RaceSieve.lean) 形式化。另一路从正侧二幂方向覆盖未分解的负侧载体，见 [certificate](../research/uniform/lean/RaceSieveTrace.lean)。若重算同源迹，还能由局部二次特征把乘子的奇偶与 Frobenius 方向绑定，见 [direction](../research/uniform/lean/RaceSieveParity.lean)。仅给独立投影值时不能使用该绑定。

第 9.2 节的选字后取标签可以用有理映射回拉与 Weil 界进一步降低失败率。第 9.3 节的双侧六标签下界成立；改用千分指数 25 至 50 的分档首次越线，门槛 252，覆盖比例下极限大于 1/3800。两项均为纸笔定理。[分档核算](../tools/race_sieve_mass.py)使用定点向下界，[混合原型](../tools/race_sieve_mix.py)采用 E0a 全窗口约数格，仍有指数规模的标签发现费用。

### 9.9 第 33 轮的两种入口

[完整推导、计费和复验](worklog/2026-12-14-sext-order.md)。固定六次入口把同源方向绑定到有符号乘子的模六类，一次顶验共享两个分圆投影。偶方向 2 的两条平方约束在已知一次整除后等价。加权因子和进位、共用短幂表和导数删项给出 Õ(1+(n/A³)^(1/5)) 环运算，允许两个载体均未分解。非零差必须在同一环中相乘后提取共同分量。

[变次数入口](../tools/race_sext.py)用同源三次种子和三幂轨道。负侧普通幂轨道长度加倍。组合计数直接排除非素数幂，另验完全幂。原始 b 位字在充分大素数上一次成功率至少 1/3−o(1)，不需要大型 A。已核验 [互补作用、取值单射和碰撞矛盾](../research/uniform/lean/RaceSextTower.lean)，完整判据为纸笔证明。现有原型要做多次扩张长幂，仍未满足冻结双栈预算。

### 9.10 第 34 轮的三幂分圆容量

[证明与复现](worklog/2026-12-14-jac-order.md)。令 J=3^(v₃(sn−1)−1)，sn≡1 mod 3。三幂层 m 的局部投影数 I≤min(m,J)。加权六边形给 ln|H_V|≤I ln 2+(2/√3)√(m I ln q ln R)。[整数六边形](../research/uniform/lean/RaceJacGrid.lean)、[分裂读数](../research/uniform/lean/RaceJacSum.lean)、[符号元](../research/uniform/lean/RaceJacTheta.lean)、[理想消分母和有限计数](../research/uniform/lean/RaceJacCount.lean)均有核心引理。规范 Jacobi 和的一次顶验覆盖 m 个共轭对。对 q 整除行列式的情形须把有限域核与主单位核分开计数。

**第 35 轮勘误。** 旧版 loss 的对数主项为 3.5m lg m，撤回原 b^(3.75+o(1)) 制证完备性断言。完全分裂时这套公开上下界无法排除平衡因子。[塔的扭转](../tools/race_jac_twist.py)在 J≥b² 时可将平移检验压到常数次。

### 9.11 第 35 轮的相对类群和多塔

[证明、勘误与复现](worklog/2026-12-14-minus-order.md)。[程序](../tools/race_jac.py)的 rankin 模式恢复三幂的 3.75 指数。默认 relative 按实类群像取商，碰撞改用 (z−1)τ(W_i)W_j，奇素数幂导子上扩张单射，结合奇特征行列式把损失降至 m lg m 主项。对公开范围内存在 J_ℓ≤b^.01 的充分大素数，生成及独验各有无 GRH 的纸笔 b^(3.5+o(1)) 位上界。强幂模数供应用一致的 Corollary 3.1。多塔仍有任意大例外，未达冻结时钟。

[相对理想与实子环](../research/uniform/lean/RaceMinus.lean)和[同一分量的非零乘积](../research/uniform/lean/RaceMinusLink.lean)给出局部 Lean 引理。共同乘积要求所有降阶差来自指数与 n 互素的扭元。乘积非零可选共同点，余类终检还要让对应余因子也在表中。不能直接用任意分量各自非零替代。全局数域、解析和复杂度连接仍属纸笔。

## 10. 以光滑移位素数选子域，以分块阶乘重建 Jacobi 和

2026-12-15。[完整推导、出处与复查方法](worklog/2026-12-15-jac-blocks.md)给出一个待独立复审的全输入候选方案。沿用统一制证第 36 轮按大小分段的思路。对辅助导子 $r$ 要求 $r-1$ 光滑，在投影后保住足够的阶。对每个分裂素数 $p$，用二项式恢复特征和的全部频率，零频 $p-2$ 一并反演。这样长幂的子域次数可压在 $b^{0.8+o(1)}$ 内，制证期望与独验最坏的纸笔估计均为 $b^{3.6+o(1)}$ 快速位操作。该估计没有使用 GRH，仍远超冻结双栈预算。

[分块阶乘、范数倍增与迹换基](../tools/race_jac_blocks.py)在云端与逐项计数及全域幂作了有限对照，另验 131 位正例的大因子段。未实现完整的新参数验证器，未作全域 Lean 证明。

### 10.1 分档周期子域、同向保阶和显式写入限制

2026-12-15 的[独立复审](worklog/2026-12-15-graded-audit.md)给出两条全域 $b^{7/2+o(1)}$ 快速位算法纸笔候选。第一条将光滑移位素数方案改为按未知真因子的对数分档，尾部可共用同一批顶验，但须逐档检查容量。第二条把倍增分档一直延伸到最小因子上界，在每档用两次 Bombieri–Vinogradov 估计选导子，无需光滑移位素数定理。两条均将随机性限于生成端。周期乘法矩阵的常数项应从整列扣除，Krylov 倍增只做整数矩阵乘法及逐项约化。

[有限核对](../tools/race_graded.py)包括等差筛、投影保阶、矩阵列、换基、131 位混合回归和失败对照。[Lean 局部结论](../research/uniform/lean/RaceGraded.lean)覆盖矩形必要次数、两种投影的保阶选择、联合失败计数和 Lucas 第 41 轮冷入口比较。全域渐近连接、有效起点和冻结时钟尚未解决。使用[加权理想秩界](worklog/2026-12-15-graded-audit.md)前，先核对最终真实支撑、加权范数预算及仍须越过的公开容量。

## 复用时先做哪几项检查

1. **共同素因子与共同方向。** 用第 5.1 节四组负对照检查验算器的量词，再对同一批素数逐字比较新旧通过集合。不能只比较通过总数。
2. **终检方向。** 在同一输入上对照六类与三类的“是否发现真因子”。交换因子会改变根表，不要求根表相等。再比较 E0a 原取样和多一位时的跳窗数。
3. **生成费用。** 保留截断、超长后缀、失败重试、合数最晚拒绝。分别报告算术成功、截止内成功和整机费用。第 3、4 节仍要支付原始长链或独立取根的费用。

本篇整理本地材料、公开仓库证明与纸面推论。尚无同时解决一般素数上的足量模数、廉价证据生成和冻结双栈时限的结论。
