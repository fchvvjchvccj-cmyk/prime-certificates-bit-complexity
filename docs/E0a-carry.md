# E0a 进位判据、单个阶见证和短字分流

本轮基线 `R0019`。继承 [双侧三幂与首对共享](E0a-sixth.md) 的真实入口和 [三元积计数](E0a-triples.md)。共同验证入口为 [CarryRace](../BitRace/CarryRace.lean)。以下三条分支共用原来的定长选择树。末节列出已验证版本。母题仍需覆盖每个充分大的素数并满足所有实际路径的逐条时限。

## 稀疏输入的完整进位消元

设 `Visible n F` 表示存在真因子 $d>1$，满足 $F\mid d-1$。对
$$n=F^3L+F+1,\quad F>0,\quad 2\mid F,\quad L^2\le F,$$
[Carry.visible_iff](../BitRace/Replay/CarryEquation.lean) 给出
$$\mathrm{Visible}(n,F)\quad\Longleftrightarrow\quad\exists x\ge2,\quad L=x^2(x-1).$$

原因是互补因子也模 $F$ 余一。写 $n=(Fx+1)(Fy+1)$ 且 $1\le x\le y$。有 $x+y=1+Fj,\ xy+j=FL$。$j$ 为正偶数，故 $y>F$，进而 $x,j<L$。代回得 $x+j+Fxj=x^2+FL$。比较小于 $F$ 的两侧低项，得 $x+j=x^2$，再得 $xj=L$。反向使用 $j=x(x-1)$ 与 $y=1+Fj-x$。

* [Carry.exception](../BitRace/Replay/CarryPower.lean) 对 $n=2^m(2^k+1)+1$、$m>0$、$2k\le5m$ 证明，存在该类因子当且仅当 $k=2m+2$。在 $k\ge2m$ 的部分，$L=2^{k-2m}$ 为二幂，$x$ 与 $x-1$ 互素，唯一可能为 $x=2$。较小 $k$ 使用系数下界。
* [Carry.sound、negative_iff、direct](../BitRace/Replay/CarryDecision.lean) 排除例外以后，$a^{(n-1)/2}=-1\bmod n$ 足以证素。若已知 Jacobi 符号为负一，得到双向等价。$m\ge2$ 且 `Mirror.choose (n%120)` 命中时可确定选底。例外直接由真因子 $2^{m+1}+1$ 拒绝。奇 $k$ 自动排除例外。这里延伸了 Lucas 第八轮的稀疏指数输入范围，仍要实际算负半幂。
* [Carry.reduced](../BitRace/Replay/CarryLoss.lean) 可少取 $d$ 层二幂。假设 $3d+2\le m,\ 2m\le k+3d,\ 2k+7d+2\le5m$ 且 $k\ne 2m+2$。令 $D=2^{m-d},s=2^d,L=2^{k+3d-2m}$。可见因子会迫使 $x>s$ 且 $L=x^2(x-s)$，从而 $x=2s$，与非例外条件冲突。
* [Carry.thin](../BitRace/Replay/CarryRise.lean) 对后一范围只需 $w=(2^k+1)2^{m-d-1}$。从 $x=g^w$ 起，在 $x,x^2,\ldots,x^{2^d}$ 中找到负一即接受。起点为一可拒绝。实际到达的合数全部失配时需计满 $d$ 次平方，另计首投影、符号比较与退出。素数上的失败集合恰为 $g^w=1$。

云端 `python3 -B -u tools/e0a/carry_window.py` 核对一般偶 $F$ 的 30416 组，1880 组有相容因子。二幂形 311 组符合例外式。$(m,k,n,a)$ 的负半幂样例有 $(3,7,1033,5),(4,9,8209,7),(6,13,524353,5),(7,15,4194433,5)$。越界输入 $(3,11,16393)$ 有因子 97，显示不能删掉位数限制。它没有给出负半幂误收的反例。

## 双侧联合时只需单个前驱素因子

第七轮 [欧几里得筛](../lean/RaceStripCriterion.lean) 来自主仓 `R0020`。与旧 Jacobi 模块合并后，两个文件族的 `run`、`minus` 等同名，所以本地仅将新增的 `Strip` 命名空间改为 `EuclidStrip`，平方剩余布尔函数改称 `eligible`。新定理均在 `BitRace.PlusTrace.EuclidStrip.Single`。

若 $F\mid n+1,\ G\mid n-1$，有一个素因子 $p$ 满足 $p\equiv\pm1\bmod F,\ p\equiv1\bmod G$，则当 $n$ 合成时有某个真因子模 $\operatorname{lcm}(F,G)$ 余一。正号取 $p$，负号取 $n/p$。只要 $n<\operatorname{lcm}(F,G)^3$，筛未命中与素性等价。[Single.one、power](../BitRace/Replay/SingleStrip.lean) 对 $G=q^{r+1}$ 用 `visible_order` 取得这个共同素因子。$q$ 的素性、阶见证、后继侧 `RightRule` 与立方条件必须成立。不能分别取两个可能不同的素因子拼凑。

### 交给 E0b、E0c 和 E3 的执行顺序

[Single.Data、pass、rare](../BitRace/Replay/StripRate.lean) 的输入为 $n\equiv3\bmod4,\ n+1=2^{s+2}u$，$u$ 奇，$q$ 是奇素数，$n-1=q^{r+1+d}v$ 且 $n<(2^{s+2}q^{r+1})^3$。额外参数必须从输入取得并复核。$v$ 不要求分解。`Single.test_iff` 的直接排程如下。

~~~text
从 Frame.ready 取 n、X，计算或验证上述分解、素性条件和宽度
若第七轮 sieve(2^(s+2) q^(r+1), n) 命中，拒绝
若 s > 0，计算后继侧 pick 与 pair，tail 的迹不为零就拒绝
w ← v q^r
x ← g^w mod n
若 x = 1，拒绝
若 x^(q^(d+1)) = 1，接受
拒绝
~~~

这里 $b=n.\mathrm{size}, K\ge16384,\ M\ge8K,\ N=\lceil(b+2)/K\rceil,\ R=(2^K)^N$。整数带和 B 栈均为空。A 栈为 `Frame.ready e d N n X`，$X=8\,\mathrm{prepend}(z,1)+3$，$g=XR^{-1}\bmod n$。复用 $X$ 的蒙哥马利代表，不再抽样。$s=0$ 时由奇素因子的模四符号省去 Lucas 迹。筛未命中本身没有提供阶证据。

[Single.obtain_power](../BitRace/Replay/StripPower.lean) 在证明中取第一个使幂变为一的下标，实际只查起点和末点。可把第一次投影实现成先算 $g^v$，再做 $r$ 次 $q$ 次幂。保留当前余数，回验继续 $d+1$ 次 $q$ 次幂。若中途确认为一，后面仍是一，可以提前结束回验。合数若总幂失败，便没有这个捷径。首投影和回验合起来的指数仍是 $n-1$。冗余蒙哥马利表示要按同余检查一。奇 $q$ 的幂不能以一次平方收费。

| 真实路径 | 单词后继需计的工作 |
|---|---|
| 素数成功及追加一位拒绝 | 参数、筛、可选迹、投影、首检、回验、末检、栈搬运与退出。追加尾位不重算后继 |
| 素数失败 | 前筛拒绝时后继为零。门禁拒绝时后继四步。已满足参数条件而投影退化时还要计到首检。其他分支回退按实记账 |
| 奇合数 | 可在参数、筛、迹或首检提前拒绝。最迟可到回验末端，不能沿用旧 `rise` 的逐次负根检查费用 |
| 小输入和大偶数 | 继承 `Dispatch` 的有限前缀表和大偶数拒绝，1 由原前缀表正确处理 |

令 $H=\mathrm{Dispatch.fixed}(K,b)$，$\ell=1+\lfloor 3b/8\rfloor$。大奇数上每次制证费为 $H+\mathrm{charged}$，核验费为 $H+\mathrm{charged}+1-\ell$。固定加性误差版用 `Remaining` 逐叶核对。普通加法链若实际从指数 1 沿同一链生成终值 $n-1$，中间只删除判定位仍然没有解除全宽写回障碍。原始时间界要用 $V$，固定误差归约另见 [精确剩余时钟](../BitRace/Replay/ExactWindow.lean)。本轮尚无长幂的合格逐位实现。

## 根计数、门禁和完整重试

[fixed_count](../BitRace/Replay/FixedRootCount.lean) 对同一个指数的全部根做三元乘积。少掉对可能阶数的求和。置 $\lambda(b)=44+13\,\mathrm{size}(b)$。当 $p$ 为素数，字值单射、非零、上界 $2^{\ell+4}$，$b\le3\ell+13,\ 2(\ell+4)\le b$，公共缩放非零且 $0<w,\ w2^{\lambda(b)}<2^b$ 时，根字数 $B$ 满足 $2bB<2^\ell$。

- 对二幂分支，若 $4\mid w$ 且 $d+1\ge\lambda(b)$，[Carry.rare](../BitRace/Replay/CarryRate.lean) 将前筛拒绝和后继失败同时放在 $g^w=1$ 中。
- 对奇 $q$ 分支，$g^{12}=1$ 的前筛拒绝也满足 $g^{3w}=1$，因为该元素同时具有四次幂和奇数次幂为一的性质。投影失败也在这个集合。只要 $3\cdot2^{\lambda(b)}\le q^{d+1}$，`Single.rare` 证明包含前筛的失败概率小于 $1/(2b)$。三倍指数只用于计数。两条证明均要求后继在该素数上至少保留对应判据的成功字。
- [Eighth.front](../BitRace/Replay/EighthCodec.lean) 给出同宽列编码，首列标记后立即放 $(X\bmod64)/8$ 的三位。其余位依然双射。须在构造整套固定机器时用这个 `Ext`，不能把任意旧帧直接当作这个布局。[Eighth.inspect、gate](../BitRace/Replay/EighthGate.lean) 先弹四位，拒绝费四步，放行费八步并精确恢复。后继不读取额外选择位。原编码和实际缩放不变。
- [Eighth.lower](../BitRace/Replay/EighthRate.lean) 对任意固定三位模式，证明新成功率至少为 $1/8-\Pr(D)$，$D$ 可取门禁前参考选择树全部失败字。若 $\Pr(D)<1/(2b)$，则成功率超过十分之一。未假定事件独立，重叠的成功字只计一次。
- [Eighth.gated](../BitRace/Replay/EighthPrice.lean) 若所有实际放行成功连同恢复共不超过 $11b^2/20$，且每个放行字满足精确核验剩余时限，则已能付清 F。证明所用总期望上界为 $H+11b^2\mu/20+4+b^2\Pr(D)$，其中 $\mu$ 为真实成功质量。未放行的旧后继不必满足竞速时限。
- [Tolerant.mixed](../BitRace/Replay/LateTenth.lean) 还允许任意十分之一成功的表，除总质量至多 $1/4096$ 的例外集外，成功、失败各付不超过 $b^2/2,b^2/512$。例外也受 E2 且计入失败重试。合数走 E3。[Hybrid.block、gated_block](../BitRace/Replay/Hybrid.lean) 可逐素数在几乎全成功、十分之一、八分之一门禁等证明中选用。要求始终是同一固定后继、同一真实选择树、同一实际时钟。它们都是有前提的归约，不能作为母题已经证明的依据。

## 外部版本与复验

协作仓库 `R0021` 的精确余量、请求门槛及固定比例代码随本批复验。主仓 `R0022` 引入第六轮余数树与 `Batch.Profile`，适合已有强同余时比较。`R0023` 的 `LucasBarrier` 用于稀疏形同族的加法链和深二幂判据对照。`R0024` 的 `LucasSweep` 已接第七轮 `Bill.family`。三轨平方只能按其布局计费，存放底数、读写其他轨、装带和转换必须补回。第七轮模块名称适配见上文。

本地基线 `R0019`。加入本说明前的源树 `R0025`，输入归档 `inputs/e0a-carry.tar` 的 SHA-256 为 `原校验值已省略`。云端独立盘 `${WORKDIR}`，Lean 4.36.0 和原 Mathlib 锁。`work` 内按顺序运行

~~~sh
python3 -B -u tools/e0a/carry_window.py
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true BitRace/CarryRace.lean
bash tools/bit-race-d3/check.sh --replay
~~~

807 项构建、404 模块的 11113 项声明、8 条冻结核对、405 次重放均通过，公理依赖只见 `propext Classical.choice Quot.sound`。完整日志 `logs/{build,strict,replay}-carry.log` 和 `logs/carry_window.log`，审计目录 `work/.lake/bit-race-d3.pCh9S3sU`。在 `carry-snapshot` 复查 `sha256sum --quiet -c ../checkpoints/{carry,carry-audit,carry_window}.sha256` 通过。独立的 `checkpoints/{f912,lucas8,batch6}.sha256` 也通过复核。
