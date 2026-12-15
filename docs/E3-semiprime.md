# 大素因子、实际放行字与跨侧候选窗

[研究总览](E3.md) · [F 前端与计时口径](E3-live.md)

本轮在 R0011 的 Dispatch.Job.block_16384 入口核对三组半素数。命名空间为 BitRace.Replay.Composite.Semiprime。固定 $K=16384,Q=69,M\ge131072$，$b=n.\mathrm{size}$，$w=1+\lfloor3b/8\rfloor$，字空间大小 $D=2^w$。原始字 $X=8(D+i)+3$，$0\le i<D$，$R=2^{K\lceil(b+2)/K\rceil}$，$a=XR^{-1}\bmod n$。五次模乘后只在 $a^{12}X\not\equiv X\bmod n$ 的分支进入恢复帧。后继没有新选择带。Bad 表示字已到达、底数合法且总幂 $a^{n-1}\not\equiv1$。Late 还要求 X 和 a 都与 n 互素。

| 输入族 | 已证明的压力 | 不能据此断言 |
|---|---|---|
| 等差数列双素因子 | 任意固定轮筛下有任意大的实例。未到达的字至多 12 个，全部到达字均为 Bad | 两因子同位长 |
| 同位长双素因子 | 每个字均为单位。例外比例指数小。二、三幂充分窗口仍大 | 每个到达字必为 Bad，或一定枚举完整窗口 |
| 第五轮跨侧筛联合族 | 同一 n 上跨侧首段全部落空，F 前筛放行的每个字均为 Bad | 两套实现必然串行付费 |

**E3 仍未闭合。** 这些字数是合数上的压力测试。它们不取代 F 的素数覆盖率。实际到达、安全输出、算术请求及算术实现开销分别验证。

## 一般绝对界

[LargeFactor.lean](../tools/e3/LargeFactor.lean) 中 Side.absolute 只要求 $n=pd$ 为达到起点的奇数、p 素、$1<d\le p$。设 $g=\gcd(p-1,d-1)$。则
$$
 \#\{z:\neg\mathrm{Bad}(M,n,z)\}\le 12+g.
$$
理由如下。

1. 已有标记字上界保证 $0<X<p$。对固定 n，标记与缩放在模 p 上单射。前筛拦截蕴含 $a^{12}=1\bmod p$，至多 12 个字。这里仅在素因子 p 上约去 X。
2. 若总幂通过，模 p 的阶整除 $p-1$ 与 $n-1=d(p-1)+d-1$，从而整除 g。多项式 $Y^g-1$ 至多有 g 个根。force 不要求 d 素。
3. 对半素数且 $g\mid12$，将同一约束用到两个素因子。总幂通过必使 $a^{12}=1\bmod n$，这种字已被前筛拦住。Pair.all_live、Pair.exact 和 Both.live 分别在两种具体同余下证明该结论。

## 轮筛、单位字和附加等式

[Semiprime.lean](../tools/e3/Semiprime.lean) 的 family 先选素数 $q\equiv73\bmod936$ 超过给定轮模 W、精度门槛和 8190，再在 $p\equiv13\bmod(q-1)$ 中选充分大的素数。两个剩余类均与相应模数互素，使用 Mathlib 的 Nat.forall_exists_prime_gt_and_modEq。此时 $n=pq\equiv13\bmod72$，$q\le D$，$g\mid12$，同时 $n-1$ 的二、三进赋值恰为 2 和 1。

- [SemiprimeRate.lean](../tools/e3/SemiprimeRate.lean) 的 words_card、mem_words 对齐实际布尔字。模 q 有 $a^{n-1}=a^{12}$（单位时）。$a^{13}\ne a\bmod q$ 足以保证 Late。每 q 个连续偏移中至多有 13 个例外。density 给出 $q\cdot\#\neg\mathrm{Late}\le26D$，abundant 对任意 $r>0$ 构造例外比例严格小于 $1/r$ 的 n。
- [MoreScreens.lean](../tools/e3/MoreScreens.lean) 的 Pair.sharp 改用大因子得到更精确的 $12+\lfloor D/q\rfloor+1$。非单位只能来自 $q\mid X$。wheel 表明只依赖 $n\bmod W$ 且不误拒大素数的表也无法排除本族，因为同余类含任意大的素数。
- Pair.screens、Pair.survives、robust 允许按 n 选一组模多项式等式。若每项命中都蕴含 $f(a)=0\bmod p$，并且各 f 在大因子域上为非零多项式，则至多再排除 $\sum_f\deg f$ 个字。总次数不超过 $D/2$ 时仍有 Late 字走到六分之一幂拒绝。多项式族须覆盖所有待讨论的命中分支。不能直接套给任意依字自适应的检查、涉及 n 的平方检测或未知成本的控制表。

## 同位长且有大间距

[DensePrime.lean](../tools/e3/DensePrime.lean) 的 balanced 对每个 $t\ge32$ 构造两个素数，证明
$$
 2^{9t}<q<p\le2^{10t},\quad p-q>2^{9t},\quad
 \mathrm{size}(p)=\mathrm{size}(q),\quad p\equiv q\bmod12,\quad
 g<2^{6t}.
$$
还同时排除了 $2^t\mid pq-1$ 和 $3^t\mid pq-1$。prime_mass 用 Chebyshev.pi_ge_of_four_le 证明 $2^{10t}$ 内的素数多于 $1000t\,2^{9t}$ 个。按位长和模 12 分组，一组多于 $8\cdot2^{9t}$ 个。固定组内最大 p 后，过小、过近、二进赋值过高和三进赋值过高的候选各至多 $2^{9t}+1$ 个。若 g 太大，用 $((p-1)/g,(q-1)/g)$ 单射计数，至多 $2^{8t}$ 个。这些集合不能覆盖整组。证明不需要素数对猜想。

[Balanced.lean](../tools/e3/Balanced.lean) 的 balanced_family 取 $t=M+b_0+W$，从而 $n=pq$ 超过位长起点 $b_0$ 且与任意给定非零 W 互素。由 $18t<b\le20t+1$ 得 $X<q$，**每一个合法字都是单位字**。Balanced.rate 给出
$$
 2^{\lfloor t/2\rfloor}\#\neg\mathrm{Late}<D.
$$
因为 $n\equiv1\bmod12$，半幂和六分之一幂报告均可用。Balanced.window 证明任取 $F=2^i3^j$、$n=Fu+1$，若前驱窗口要求 $u<(FH)^2$，必有 $H>2^{4t}$。这只约束该充分条件要求的宽度，不排除先命中或批量处理。

## 第五轮联合接入

[CrossPair.lean](../tools/e3/CrossPair.lean) 直接导入主仓 R0109 的 RaceCrossBarrier。此节 p 是较小素数。对任意 $\gcd(72,r)=1$，调用 Cross.avoid 于 $7r$，取 $p\equiv43\bmod72$，使 $p-1,p+1$ 都与 $7r$ 互素。令 $u_0=(p-1)/6$，有 $\gcd(u_0,12r)=1$。用 CRT 和素数等差数列选取
$$
 q>16p+16,\qquad q\equiv1\bmod72r,\qquad q\equiv7\bmod(p-1).
$$
可另设任意因子下限和位长下限。于是 $n=pq\equiv43\bmod72$，$n,n-1,n+1$ 均与 r 互素，且 $\gcd(p-1,q-1)\mid6$。新增第二条同余需要改造 lateComposite 的构造，原存在性定理本身不保证它。

Both.joint 联合 Cross.actual、wide、paidOver、all 与加强后的 Both.miss。对每个 $B\ge1$，实际分支为 Cross.Free.sieve 的否定，算术判定拒绝。取 $u=(n+1)/4,H=\mathrm{Cross.width}(2,u,3)$，第一段 $12(i+1)+1$ 在 $i<H-1$ 全部落空，因为候选小于 q 且不同于 p。若有从 Fin $(H-1)$ 到 Fin T 的单射，已证 $T>U(b)\ge V(b)$。重新排序、整段排除和提前改道不由此下界覆盖。

在同一个 n 上，F 的五次模乘至多拦住 12 个字，其余所有字总幂失败。此结论使用真实标记、缩放和 Frame.reject。没有把两个实现的最坏费用相加。第五轮的指定根选参与任意抽样字并不等价，保留 [LiftReuse](../tools/e3/LiftReuse.lean) 的零因子回退。

## 后继收费

[SemiprimeBill.lean](../tools/e3/SemiprimeBill.lean) 的 Pair.first 不预设首项 k 为素数。首项合法时，若 $k=2$ 则只请求一次商幂，因不等于正负一拒绝。若 $k>2$，认证失败就停止，认证成功后多请求一次 k 次幂并在回验拒绝。本路径不进入重复项、累积乘积判零、指数太短或最终 gcd。最后一项在 Reuse 中已经删除。固定先请求 2 的规则无需额外证书，其他请求依赖实际生成器。

- 显式产生 $(n-1)/k$ 且 $2\le k\le6$ 时，链下标 $t\ge b-4$。对于合法的大 k，若先产生商幂再对其余数做 k 次幂，两段下标和 $t\ge b-1$。后者不适用于未回验的认证失败。
- Span.slope、charged 证明若同一条实际放行路径的后继实付 $T\ge b(t-\lfloor b/3\rfloor)$，则 $23T>15b^2$。安全 Job 从 Frame.ready 出发的 Runs 输出 false。fast_cap 在该实付假设覆盖所有放行单位字时限制满足预算的字数。
- Span.frozen 另证若 $T\ge b(t-\lfloor b/4\rfloor)$，则 $T>V(b)+C$，允许 $C\le b$。两个下界的免费次数不同。前者只排除联合充分预算，后者触及原限时。未证明所有正确实现都要付这些成本。

## 独立回归与复现

[semiprime.py](../tools/e3/semiprime.py) 在云端逐字检查。小整数用试除确认因子，位长未达 F 起点，只用于算术回归。

| 因子 | 位长 | 全字数 | 通过前筛且总幂失败的单位字 |
|---|---:|---:|---:|
| 16788973、9433 | 38 | 32768 | 32765 |
| 3145981、2097169 | 43 | 131072 | 131072 |
| 245521、8467 | 31 | 4096 | 4096 |

第三例的跨侧首段 2730 项全部落空。另测 d 为 9、25、105、1001 的普通合数。131072 位回归取已知因子 9433，另一个余因子没有声明素性。n 与 997 以内全部素数互素。调用协作版 marked_order.compare 执行五次模乘，原始偏移 0、1、全一均为单位且放行。模 9433 的半幂余数依次为 4336、7808、318，总幂余数为 927、8818、6794。只用因子验证失败，没有给后继额外输入。后继限额 11204262511，按六分之一幂下标与上述三分之一免费假设计算的下界为 11452809216。

继续使用 [上一轮](E3-live.md) 的 view8 和固定 Lean 4.36.0 库。主仓 R0109 的 11 个 RaceCross 模块与云端依赖源码去掉行末 CR 后一致，重检了上游 strict.sha256。[第一组](../tools/e3/semiprime.sh) 严格编译和重放 5 模块，检查 28 项声明。[第二组](../tools/e3/cross-pair.sh) 另有 3 模块、15 项声明。日志目录 logs/phase9/semiprime.KZ40Vwgi、logs/phase9/cross.BNe7h1Wu。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_PATH="$p/mathlib/lib" LEAN_NUM_THREADS=4
export E3_LOG_DIR=logs/phase9
(cd view8 && lake -f offline.toml build BitRace.EF.Criterion.ChainBudget BitRace.EF.Criterion.SingleDecision BitRace.Replay.TwoTests BitRace.ShortRace)
(cd ${WORKDIR}/lean && sha256sum --quiet -c ../checkpoints/strict.sha256)
bash tools/e3/semiprime.sh view8/.lake/build/lib/lean
bash tools/e3/cross-pair.sh view8/.lake/build/lib/lean
python3 -IB tools/e3/semiprime.py view8/tools
```

本地提交 R0200。11 个运行文件已用 e3-final9.tar 对照云端逐字节核验。云端 ${WORKDIR}/checkpoints/phase9/final 的 SHA-256 为 原校验值已省略。

## Lucas 共享幂与同字分离

[LucasLink.lean](../tools/e3/LucasLink.lean) 采用主仓 R0023 的 LucasFusion、LucasFlex、LucasGap、LucasBarrier。以下定理在 BitRace.Replay.Composite.LucasLink 内。取 $k=2m+1$，$H=2^r(2^k+1)$，$n=2H+1$，$a$ 为恢复帧对应的实际缩放底数。符号 $R(m)=(4^m-1)/3$ 只表示几何和，与前端的蒙哥马利基数分开。

| 路径 | 普通模乘次数 | 保留的语义 |
|---|---:|---|
| direct 通过 halfUpper 直接取半幂 | $r+k+1$ | Reuse 以 2 开始的完整报告 |
| shortPrefix、linked 利用长度为 s 的星形链 | $r+2m+s$ 到达六分之一幂 | LiftReuse 完整报告，替换首指数后得到 Reuse 完整报告 |
| 弱根、强根、未匹配续算 | 分别再用 0、1、2 次 | 弱根为负一，强根满足平方加一等于自身，其余保留立方 |

shortPrefix 在 liftStar 给出的 $2^rR(m)$ 后倍增并加 $2^r$，从 starUpper 中截去最后两步。starBinary 可提供长度至多 $2l$ 的星形链，其中 $0<m<2^{l+1}$。LucasFusion.replay 在任意模数上重放乘法，不要求底数为单位。afterHalf 和 afterRoot 直接消费余数，保留任意认证函数及后续请求。平方结果可复用时回退共两次乘法。此处没有给比较、加一和归约安排免费指令。

**不用算出半幂的下界。** 设普通加法链长为 $L$，含 A 与 B（B 可为零），满足 $3A=3B+jH$ 且 $\gcd(j,3)=1$。对 $2^t\le k$，shifted 证明
$$
 5(r+k)+t\le5L+10.
$$
原 generalLower 还要求 H 出现在链内。本证明改用 $2^{r+k}\le3A$。generalWeight 给出 $2^t\le2(\mathrm{wt}(A)+\mathrm{wt}(B))$，weightBound 给出 $A^5\mathrm{wt}(Y)\le32^L$，其中 $Y=A,B$。合并时常数 $4\cdot3^5\le2^{10}$。因此若 $k\ge2^{5d+16}$，仅达到两个平移端点就需要超过 $r+k+1+d$ 次模乘。显式短幂取 $A=H/3,B=0,j=1$。本结论针对形式指数链，未覆盖模 n 下的偶然碰撞、按阶降幂或其他算法。

**同一实际字。** actual 取任意大的 $u=M+b_0$，$m=3+18u$，$r=0$，$n=2^{8+36u}+3$。有 $259\mid n$ 且 $n\equiv7\pmod{36}$。在真实字区间内用 CRT 使 $a\equiv2\pmod{259}$。模 259 有 $2^{13}\ne2$，前筛放行，又有 $a^{n-1}\equiv64$。fallback 证明这排除了两种负一捷径。separation 对任意 d 选择足够大的同族合数与同一字，两个报告都在首请求拒绝，短幂尚未回退就已比直接半幂多出超过 d 步。此处不要求全模单位。额外试除 7 或 37 会阻断此族，不能与同位长半素数族混用。

**给 E0a 和 E0c 的接口。** 若只需按先后顺序消费首项 2，可在这类稀疏指数上直接走 direct。后续确实共用因子 3 时须另比联合成本。shifted_bill 在 $b\ge300$ 且 $T\ge b(L-\lfloor b/3\rfloor)$ 时推出 $23T>15b^2$。这项实付假设需由具体运行轨迹证明。LiftReuse.cube 要求两条轨已经装好相同余数，仅其两次模乘花费 $2(N+1)((20K+8)N+4)$ 步。星形链的生成、轨道复制、常量装载、根比较、控制转移和复位还缺整机上界。不得把报告中的一次幂请求当作一次双栈指令。

复验沿用上文环境。主仓以 git archive 从 R0023 导出 lean/Lucas{Fusion,Flex,Gap,Barrier}.lean，上传至上述云端目录。e3-star9.tar 的 SHA-256 为 原校验值已省略。按以下命令复验 [lucas-link.sh](../tools/e3/lucas-link.sh)，保留日志与清单。

```bash
mkdir -p star9
tar xf e3-star9.tar -C star9
E3_LOG_DIR=logs/phase9 bash tools/e3/lucas-link.sh view8/.lake/build/lib/lean star9/lean
```

本地提交 R0201。云端从 e3-final9b.tar 逐字节比对两份运行文件，严格编译和内核重放四个上游模块与 LucasLink，11 项公理检查通过。日志 logs/phase9/lucas.rgx6anBJ。已复查两组清单，${WORKDIR}/checkpoints/phase9/star 的 SHA-256 为 原校验值已省略。

## 真实栈高与精确剩余时限

[ReadyProfile.lean](../tools/e3/ReadyProfile.lean) 已对接 F 端 R0021 的 FixedFraction 与 ExactRace。适配主仓 R0022 中 RaceBatchProfile 的 Counts 至 cost，仅保留 Runs 归纳，不引入多项式流程。已核对该轮云端 strict.sha256。

设 $N=\lfloor(b+K+1)/K\rfloor$。恢复帧初高 $I=(5K+2)N+1$，另一栈空。令 $P,J,R,C$ 分别为总高峰值、末高、读取次数和消耗的选择位。后继在空选择带上运行。frame 与 exact_limit 对实际到达路径证明
$$
 P+(P-J)+R+C\le I+T,\qquad
 H+P+(P-J)+R+C+1\le V(b)+c+w+I .
$$
第二式要求 Job.Remaining。$H=\mathrm{Dispatch.fixed}(K,b)$，$T=\mathrm{Job.steps}(n,z)$。ticks 本身的 time 已是 $T+1$，故第一式两边消去停机步。第二式的 1 由核验尾检产生。保留末栈时不收未发生的清栈费用。不能以零初栈重算后继。

固定 $K=16384$，$M\ge131072$，$c\le b$。budget 使用 fixed_lower 和 CM.U_upper，推出 $3(T+I)<2b^2$。cap 因而要求 $3(P+(P-J)+R+C)<2b^2$，若停机清栈则 $3P<b^2$。此项直接来自指令，无逐节点付费假设。另一个结论 paid 对显式产生 $(n-1)/k$、$k\mid n-1$、$k\le6$ 的链仍有条件。若第 i 项同路径付出至少 $b(i-\lfloor b/3\rfloor)$ 步，则连新版 Remaining 也不满足。这里用初高至少 $4b$ 吸收指数长度估计的四位误差。$c\le b$ 可由固定常数提高起点保证。

**新增筛选。** intersect 允许任意依赖该合数的放行字集 D。只要 $|D|>\#\neg\mathrm{Late}$，存在一个放行的 Late 字。passing 在同位长族上只要求 $2^{\lfloor t/2\rfloor}|D|\ge2^w$。同一字通过真实前筛、为单位、两套首项报告拒绝且两个负一捷径均失败。obstruction 将该结果接到同一 Job，若所有此类放行字均违反峰值约束或满足 paid 的支出条件，则精确时限失败。素数一成成功不保证合数放行任何字。此处没有假设新增筛具体怎样产生 D。

**同路径账单。** 半幂路线需要计新增筛、半幂、正负一比较、搬运与退出。LiftReuse 路线在上述字上计新增筛、六分之一幂、弱根比较、一次平方、强根比较、乘回、半幂比较、搬运与退出。ledger 将后者的两次已装载模乘合并为 cubeBill，其余操作分别由调用方给出同次运行的互不重叠步数。没有把两条路线相加，也不把只判 yes 的两项融合版当作必须乘回。禁止把峰值下界与同段算术费简单相加。

以 $b=131072,c=0$ 为例，$w=49153$，$H=166318246$，$V=11453802336$，$T\le11287533242$。$I=737299$，故峰值最多 11288270541 位，清栈时最多 5644135270 位。两次已装载模乘花费 58983920 步，其他段合计最多 11228549322 步。按 paid 假设，单独求幂已需至少 11452809216 步。未给出满足整机时限的算术实现。素数失败时的 $b^2/512$ 不用于这些合数。

**复验。** 在上述数据盘目录和相同 Lean 环境中，以 view8 为独立副本 view9 的起点。用 Git 导出 R0021 的 BitRace、BitRace.lean 覆盖副本，e3-F9.tar 的 SHA-256 为 原校验值已省略。构建 FixedFraction 共 471 项。用 [ready-profile.sh](../tools/e3/ready-profile.sh) 严格编译并重放 SemiprimeBill、Balanced、LucasLink、ReadyProfile，10 项公理检查通过。日志 logs/phase9/F9.log 和 logs/phase9/ready.EmcQyrgn。

```bash
(cd view9 && lake -f offline.toml build BitRace.FixedFraction)
E3_LOG_DIR=logs/phase9 bash tools/e3/ready-profile.sh view9/.lake/build/lib/lean logs/phase9/lucas.build/lib
```

本地提交 R0202。云端 e3-final9c.tar 对照两份运行文件逐字节一致。已复查 ${WORKDIR}/checkpoints/phase9/ready，SHA-256 为 原校验值已省略。
