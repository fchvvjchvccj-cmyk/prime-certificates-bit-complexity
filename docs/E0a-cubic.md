# E0a · 一份三次环见证、跨模数同步和两次判别式终检

2026-12-13，任务 `L-prime-certificates-faster-uniform-bit-race`。本地分支 研究版，起点 R0026，源码 R0027。冻结命题未解。

## 结论与已有工作的关系

令 $N=n^2+n+1$。给定 $M>1$、$M\mid N$、$3\nmid M$ 和 M 的可核验素因子分解。**一份三次环元素、一个环参数、一次顶层等式及每个不同素因子一个降阶测试**就能证明

$$
\forall p\mid n\text{ 素},\ \exists i_p\in\{0,1,2\},\quad p\equiv n^{i_p}\pmod M .
$$

同一个 $i_p$ 适用于 M 的全部因子。若只检查降阶范数积非零，改成存在一个这样的 p，仍足以做本轮终检。新门不依赖 $n-1$ 的分解。需要寻找并核验 M 的分解，这项代价可能更重。三次环的维数固定，M 的描述、降阶次数、幂指数都没有固定。

用 $N$ 的因子判素有 [Williams 与 Judd 的先例](https://dms.umontreal.ca/~andrew/PDF/HCWilliams.pdf)，另见 [Roettger 与 Williams 的三次序列论文](https://www.fq.math.ca/Papers/59-3/roettger07022020rev.pdf)。已知剩余类后还有 [Lenstra 的一般除数算法](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984b/art.pdf)，一般阈值可低到 $M^3>n$。这里关注本项目的不同问题。怎样同时取得公共指数、用短指数验证、只检查两个整数判别式、用有限随机字生成，并指出哪一种双栈实现必超时。未主张这些独立数学工具是文献首创。

下文代数、概率和独立性是纸笔证明。[CubicGate.lean](../tools/e0a/CubicGate.lean) 形式化从同步轨道到终检的推理、平方根恢复式和装卸所需不等式。未在 Lean 中形式化三次环的上游或编译一台机器。[cubic_gate.py](../tools/e0a/cubic_gate.py) 是独立的有限计算和回归，输入构造针对样例。

## 用同一个根选取所有方向

设 $\omega^2+\omega+1=0$。在 $E=\mathbb Z[\omega]$ 中取评价核 $I=(M,\omega-n)$。其指数 M。此环按复绝对值平方为欧几里得环，除法后把两个实基坐标分别舍入，余量范数至多 $3/4$。故 $I=(\alpha)$，可乘六次单位旋转到

$$\alpha=A-B\omega,\quad A,B>0,\qquad M=A^2+AB+B^2,\qquad A\equiv Bn\bmod M.$$

这里主理想指数是乘法矩阵的行列式。若有素数同时整除 A 和 B，则也整除 $n-\omega$ 的两个系数，矛盾。边界上只能有单位。由范数式有 $\gcd(B,M)=1$。实际核验这几条整数条件就足够。各 $\ell\mid M$ 素数满足 $\ell\equiv1\bmod 6$，因为 n 模 $\ell$ 阶为 3。对每个不同的 $\ell$ 取同方向的 $\pi_\ell=C-D\omega$，即范数 $\ell$ 且 $C\equiv Dn\bmod\ell$。有 $\pi_\ell\mid\alpha$。只要 M 给出合格分解，不必分解 N 的其余部分。

对 $\delta_\ell=\alpha/\pi_\ell$，有

$$\gcd(M,\delta_\ell(n))=M/\ell.$$

证明是在 $E/(\alpha)\simeq\mathbb Z/M$ 中，$\delta_\ell$ 的加法阶为 $\ell$，因 $\alpha\mid k\delta_\ell$ 恰等于 $\pi_\ell\mid k$。所以一次降阶正好检查整个 $\ell$ 主分量的顶层，包括有重数时。$\delta_\ell$ 的坐标绝对值至多 $2\sqrt{M/\ell}$。用欧几里得算法得到这些数据即可，样例脚本对小 $\ell$ 直接找 C、D。

## 三次环、同一个 Frobenius 置换

设 $n>1$。采用 [Shanks 型多项式](https://digitalarchive.library.bogazici.edu.tr/server/api/core/bitstreams/af701575-e2ab-4b67-810c-a8c5e4adfa70/content#page=39)

$$R=(\mathbb Z/n)[X]/(X^3-tX^2-(t+3)X-1),\qquad \sigma X=-1-1/X.$$

要求 $\gcd(n,t^2+3t+9)=1$。常数项和代入 $-1$ 的结果为单位，故变换有定义。直接代入得它置换根，三次复合为恒等。判别式为 $(t^2+3t+9)^2$。在每个 $p\mid n$ 的代数闭包中根互异，固定根须满足 $X^2+X+1=0$，代回原式会导致 $t^2+3t+9=0$。所以 $\sigma$ 在三个根上是三循环。Frobenius 与其交换，必为 $\sigma^{i_p}$。这个置换只依赖环和 p。

对单位 u 检查 $u\sigma u\sigma^2u=1$，此时写 $[a+b\omega]u=u^a(\sigma u)^b$，负指数可借另两个共轭消去。范数一使它成为 E 的乘法式模作用。检查

$$u^A=(\sigma u)^B,\qquad
D_*=\prod_{\ell\mid M\ \mathrm{素}} \operatorname{Norm}_{R}( [\delta_\ell]u-1).$$

这里范数为乘法行列式，也等于三共轭之积。可容许两份 u 各过顶层等式，按 $\ell$ 选其中一份做降阶。顶层是 $[\alpha]u=1$，乘共轭算子即 $u^M=1$。由 $B^{-1}\bmod M$ 得 $\sigma u=u^n$。故在任一根处取值 x，均有 $x^p=x^{n^{i_p}}$。若 $\gcd(D_*,n)=1$，每个 $\ell$ 所选的 x 均有 $x^{\delta_\ell(n)}\ne1$，其阶含有完整的 $\ell^{v_\ell(M)}$。由此逐素数幂合并得到开头的结论。允许不同 x，不能改变环上的置换。反向看，对每个 $h>1$ 整除 M，n 模 h 阶为 3，正好是 Restriction n h 的定义。

若仅 $D_*\ne0\bmod n$，则存在 $p^e\parallel n$ 使积模 $p^e$ 非零。若某项范数模 p 为零，有一个根处降阶值为 1。由于 $\sigma u=u^n$，另两根处也为 1，模 p 的环中该元素等于 1。它的 M 次幂等于 1，且 $p\nmid M$，由 $1+p^jz$ 的二项展开逐次提升到模 $p^e$ 仍为 1，矛盾。因此此 p 上所有降阶都有效。这个版本不能交付全称 Restriction。

## 为什么这些贡献独立

取 $M=\prod_{j=1}^m h_j$，$h_j$ 为不同素数的完整幂。各自独立检查允许 $3^m$ 个单位剩余类，共同指数只留 3 个。全局指数恰为 $\varphi(M)/3$，相对逐项轨道多去掉因子 $3^{m-1}$。同一个素数的低次幂不另计。这是允许类的精确计数，不能解释成实际素因子独立随机，也不能叠加到旧分数 S 上。

给定任意多个任意大的不同素数 $\ell\equiv1\bmod 6$，分别选三次本原根，再用 CRT 和 [狄利克雷定理](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf) 得无穷多素数 n 同时命中。每项指数 $(\ell-1)/3$ 可任意大。该构造没有控制 n 相对指定乘积的大小，不能推出指定子集在这些 n 上总能达到终检阈值。

**反例。** $1537=29\cdot53$，$M=91=7\cdot13$，$(A,B)=(1,9)$。29 在模 7 下为 1，模 13 下为 3 即 $n$，53 由互补关系也分别满足。29 和 53 均无公共指数。脚本发现并核实此数过下述两次检查及小因子门。只交不同模数的局部证明会误判。

## 两个判别式覆盖全部可能的因子对

只要求一个素因子 p 有共同指数。写 $n=pq$，若 n 合数则 $p,q>1$。由 $n^3\equiv1\bmod M$，交换后只有 $(1,n)$ 或 $(n^2,n^2)$ 两种配对。先检查 $n\bmod M$ 和 $n^2\bmod M$ 都不整除 n，则 $p,q>M$。令

$$ (A+B)n<M^3 . $$

因 $(A+B)^2\le4M/3$，$M^5>4n^2/3$ 已充分。此处 M 只需约 $n^{2/5}$，代价是附加两次小除数检查和以下两个判别式。对第一对，$M^2\mid(p-1)(Bq-A)$。对第二对，$M^2\mid(p-n^2)(q-n^2)$。故分别有

$$
Ap+Bq\equiv A+Bn\pmod {M^2},\qquad
p+q\equiv (n^2)^{-1}(n+n^4)\pmod {M^2}.
$$

两个左端都小于 $M^2$，因为 $M(Ap+Bq)\le(A+B)n$ 且 $A+B\ge2$。所以取最小非负余数就得到唯一候选整数和。对 $ax+by=T$，$xy=n$，若 $T^2-4abn$ 是非负平方 $z^2$，只需对两种符号检查 $2ax=T\pm z$、$2by=T\mp z$，整除并回验 $x,y>1$ 及乘积。排除所有候选即可判素。Lean 的 sound 使用 clear 作为准确排除命题，square 给出解必在这两种符号中。无需把任意平方都视为合数。

若 $M>2n+1$，可完全跳过这些检查。由 $n^2\equiv-n-1\bmod M$，三个余数中只有 n 落在 $[2,n]$，见 large。于是对每个素数 $n\ge7$ 取 $M=N/\gcd(3,N)$ 都有足够的算术证据。若 $3\mid N$ 则 $n\equiv1\bmod 3$ 且 $N\equiv3\bmod9$。此结论是存在性覆盖。M 可能有超过 n 的大素因子，直接递归核验它不能假设规模递减。素数分解和子证明没有预算保证。

## 两个标量种子合成一个环元素

以下 n 为素数，且合格的 M 已备好。每次从模 n 均匀独立选择 $t,c,d$。只需统计满足 $\sigma X=X^n$ 且环为域的 t，算法可直接尝试并在失败时退出本叶。

1. 方程 $x^{n+1}+x+1=0$ 给出 $x^n=-1-1/x$，有 $n+1$ 个不同根。导数 $x^n+1$ 与原式无公共根。去掉至多两个固定点，其余都是长三的 Frobenius 轨道。$t=(x^3-3x-1)/(x^2+x)$ 在轨道上不变，且一组 t 至多三根。每个轨道对应一个不可约三次式，故好 t 比例至少 $(n-1)/(3n)$。
2. 此时 $R=\mathbb F_{n^3}$。映射 $z\mapsto z/\sigma z$ 的核是标量群，像为阶 N 的循环范数一群。取 $z=X+c$，再以 $\beta=(n-\omega)/\alpha$ 作用于其像，得到 u。由于 $\beta(n)=BN/M$ 且 $\gcd(B,M)=1$，这是从射影乘法群到 M 阶群的满射。式子
   $$\beta=\big(n(A+B)+B+(nB-A)\omega\big)/M$$
   展示了投影仍有多长。对每个 $\ell$，漏掉完整主分量的原像为指数 $\ell$ 的子群。
3. 加入无穷远点 1 后，$\{X+c\}$ 成为射影平面的一条线 L。它有 [Singer 差集](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i1p38/pdf/) 性质。任一非标量 g 不可能保留二维子空间，否则该子空间也对 $\mathbb F_n[g]=R$ 稳定。因此 L 和 gL 恰交于一点，各非单位比值恰出现一次。令 $k_i$ 为 L 在上述子群的各陪集中的点数，则
   $$\sum_i k_i=n+1,\quad\sum_i k_i(k_i-1)=N/\ell-1,\quad
   \sum_i(k_i-(n+1)/\ell)^2=n(1-1/\ell).$$
   因而随机标量 c 对该 $\ell$ 的失败率至多 $(1+1/n)/\ell+1/\sqrt n$。
4. 令 $m$ 为不同素因子数，$7^m\le N<4^b$，故 $m<b$。两次独立标量同时漏掉任一目标的概率由并集界至多
   $$2(1+1/n)^2\sum_{\ell\mid M,\ \ell\ {\rm prime}}\ell^{-2}+2m/n
     < (1+1/n)^2/9+2m/n.$$
   用了 $\ell=6j+1$ 及 $\sum_{j\ge1}1/j^2<2$。$n\ge128$ 时 $m\le b-1\le n/16$，所以上式小于 $1/4$。这里没有假设不同 $\ell$ 独立。
5. 若 u 和 v 合起来全覆盖，按每个 $\ell$ 令 k 模 $\ell$ 为 0（u 成功）或 1（仅 v 成功），用 CRT 取代表。$w=u v^k$ 对每个 $\ell$ 都有完整主分量，因为在该阶为 $\ell$ 的降阶像中，前一情形第二项消失，后一情形第一项消失。验证者只用 t 和 w，再加上目标分解信息。CRT 与这次额外幂都要收费。

若各用 b 位，任一抽值达到 n 就拒绝，本次固定读 $3b$ 位，命中好 t 和全覆盖的比例大于 $3/128$，因为 $(n/2^b)^3>1/8$、好 t 比例大于 $1/4$。此界要求终检对该素数可用，例如 large，且生成所需分解、算术均能完成。若一次全叶的最坏费用为 T，冻结式的加权制证费用小于 $128T/3$。这里用固定长度前缀树和归一化计费，没有在机器内部无限重试，也没有得到 T 的合格上界。

## 双栈限制与交叉接口

一次顶层等式的两个指数只有约半个 M 的位长，但仍须做环运算。令 $L=\lfloor\log_2\max(A,B)\rfloor$。由 $(A+B)n<M^3$ 得 $n^2<M^5$，又 $M\le(A+B)^2<2^{2(L+2)}$。故 $b\le5L+10$。Lean 的 traffic 证明 $b\ge256$ 时 $4bL>3b^2/4$。若按二进制逐平方至少 L 轮，每轮从栈完整弹出两个 b 位坐标并重新压入两个 b 位坐标，冻结指令一次只能弹或压一位，单这部分至少 $4bL$ 步。三个坐标时只会更大。

冻结题面有合法路径每次 $b>64$ 取 $s=\lfloor b/2\rfloor+2$ 直至至多 64。归纳得该路径 bill 的 k=1 版本至多 $3b^2/4$，因为 $bs+3s^2/4\le3b^2/4$，代入 $s\le b/2+2$ 只需 $b^2-56b-48\ge0$。k=0 更小。所以这种完整装卸方案在所述长路径上不能用作限时验证器。此下界只针对这种排程，不适用于驻留、跨轮融合或不同证据。没有把域乘法换算成一个双栈步骤。生成、分解、降阶、CRT、判别式、任意伪证的超时清理及 Miller 比较都未完成。

- Lucas 组可研究把三共轭的两独立坐标跨轮驻留，以及用同一投影生成两份 u。优先避免每轮四次 b 位装卸。
- 统一制证组可直接把存在一个同步 p 的证明交给 sound，或在大模数时交给 large。非零范数积版本不可交给全称入口。
- E3 组可用 1537 检查不相容轨道，任何合数路径还要核算实际拒绝时间。该小反例不声称穿过现有前筛。
- 共享变量在这里有具体数学内容，即同一个根置换。未将算术张量几何中的图权重等同于双栈时钟。

下一步应优先尝试用未分解的余因子约束代替逐素数降阶，或者找到无需长投影的见证。单纯压缩系数并逐轮搬运已碰到上面的障碍。

## 云端复验与续算

独立盘 ${WORKDIR}。report 同题因缺 gh 失败，见 logs/report-orient。沿用上轮 Mathlib 和 Lean 4.36.0，设置 TMPDIR、TEMP、TMP 为该工作目录下 tmp，缓存和状态在 cache 和 state。仅需 Mathlib。命令如下。

~~~bash
cd ${WORKDIR}
root=${WORKDIR}/rootfs/opt
export PATH="$root/lean/bin:$PATH" LEAN_PATH="$PWD:$root/mathlib/lib" LEAN_NUM_THREADS=3
export TMPDIR="$PWD/tmp" TEMP="$PWD/tmp" TMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/cache" XDG_STATE_HOME="$PWD/state"
opts=(-j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${opts[@]}" -o CubicGate.olean CubicGate.lean
leanchecker -v CubicGate
lean "${opts[@]}" tmp/hi/CubicAudit.lean
python3 -B cubic_gate.py
sha256sum --quiet -c checkpoints/CubicGate.sha256 checkpoints/CubicGate.verified checkpoints/cubic-gate.sha256
~~~

已核对本地与云端两源文件哈希。严格编译、重放、10 条公理检查通过，仅用 propext、Classical.choice、Quot.sound 的子集。最后检查点即上述三份清单，日志 logs/strict-CubicGate、logs/replay-CubicGate、logs/axioms-CubicGate、logs/cubic-gate。未整库重编。脚本逐个检查 5 至 83 的素数定向参数数目、差集、降阶及其中两次重复幂。212 位演示取

~~~text
n = 4640433884274959494852856792666394498509844873145428265652613367
M = 38639850194399318418517327
A = 1173861203769
B = 5545474114058
t = 1, c = 4, d = 5
M 的素因子 = 7 13 19 31 37 43 61 67 73 79 97 103 109 127 139
~~~

两点各自仅漏 7 或 13，合成后单点通过全部测试和单位条件。按旧 d=3 只用这些模数，双计上界 170 仍小于 636，而新门已经判素。脚本搜索中的底数 2 预检只用来选样，不作为素性依据。完整输出留云端。
