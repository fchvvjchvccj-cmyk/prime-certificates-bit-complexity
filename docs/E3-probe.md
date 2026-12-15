# E3 第四十一轮 · 主动取得辅助因子后的一元判素

L-prime-certificates-faster-uniform-bit-race。源码 R0196。另见[局部探测、单字联合概率](E3-probe-word.md)、[无已知因子的回退](E3-probe-strip.md)、[云端核验和费用](E3-probe-machine.md)。延续[双侧单迹](E3-signed-trace.md)。本篇的同域判素核心有 Lean 证明，格恢复、复杂度和参数为数学证明及整数验证。

## 1. 可核验的入口

$n=PM+\varepsilon,\ P=2^j\ge4,\ \varepsilon=\pm1,\ M>1$ 奇。按 n 模 4 定方向，从 $n-\varepsilon$ 取完整二部。**不要求 M 在模 P 下余正负一。** 接收 $1<p,\ p^2\le M,\ p\mid M,\ p\equiv\sigma\bmod P$，σ 为正负一。先不相信 p 素。记 $Q=M/p$。对任意已知模数 A 记 Clear(A,Y) 为不存在
$$d\mid Y,\quad 1<d,\quad d^2\le Y,\quad d\equiv\pm1\bmod A.$$
验证器先算 Clear(P,p)、Clear(Pp,n)，再用一个 T 检查
$$D_{(p-\sigma)/4}(T)=0\bmod p,\qquad W=D_Q(T)\bmod n,\quad Y_0=D_{P/4}(W),\quad Y_0\ne0,\quad D_p(Y_0)=0\bmod n.$$
后两项在模 n 下。辅助枚举出现因子时拒绝这个 p，不能由此拒绝 n；主枚举有真因子才直接判合。证书失败均可交回后继。

辅助零门对每个素因子 l 强制 $P\mid l\pm1$，若 p 合成则其最小素因子违反 Clear(P,p)。主门由复合得 $D_{Pp/4}(W)=D_{PM/4}(T)=0$。$D_p(W)=W$ 会推出 $Y_0=D_{P/4}(D_p(W))=0$。反向若 $Y_0=0$，在自由二次代数取 $x+x^{-1}=W$，有 $x^P=1$，由 p 的方向得 $D_p(W)=W$。两个非退化条件在主门之下等价，合数环同样成立。

主门还给 $x^{Pp/2}=-1,\ Z=x^P,\ Z^p=1$。由非退化 $Z\ne1$。p 与 n 互素，几何和给 $Z-1=(Z-1)^2b$。取包含 $1-(Z-1)b$ 的极大理想，得到同一剩余域中 $Z\ne1$，特征为真实素因子 q。该域中 x 的阶除 Pp，含完整 P 且不除 P，p 已认证，故阶恰为 Pp。Frobenius 保持或交换两个根，$Pp\mid q\pm1$。若 $q\equiv\delta\bmod Pp$，则 $n/q\equiv\varepsilon\delta\bmod Pp$。合成时较小一端违反 Clear(Pp,n)。根退化、部分分量退化、n 有重数、p 在 M 中重复都不影响证法。用的是同一分量，参考[研究桥第 5 节](RESEARCH-PRIME-BRIDGES.md)和[统一制证第 33 轮](worklog/2026-12-14-sext-order.md)。

**重数的额外收益。** 取原迹根 α，$x=\alpha^Q$。在同一剩余分量可取这样的 α，例如直接在原代数对 $\alpha^{PQ}-1$ 用上述稳定性，或在特征 q 的代数闭包取原迹根，复合给 x 或其逆。$\operatorname{ord}\alpha\mid PM$ 且不除 $PM/p$。若 $p^\nu\parallel M$，则 $Pp^\nu\mid\operatorname{ord}\alpha$。可在认证 p 后用更大的已知模数。基础界只用 Pp，最终验证器默认用完整重数，强制对照时仍用 Pp。若 p 是恶意合数，必须同时通过独立的辅助排除及零门才会接受。没有假定 $\gcd(p,Q)=1$。

Lean 入口 [ProbeOrder.signedGate](../tools/e3/ProbeOrder.lean)，[ProbeGate](../tools/e3/ProbeGate.lean) 处理小端、辅助素性、主阶方向和非退化等价，ordinal 与 liftOrder 抽取阶及重数。[ProbeSplit](../tools/e3/ProbeSplit.lean) 含局部 GCD、平方根、带号行整除和有限余量代数。[ProbeCases](../tools/e3/ProbeCases.lean) 用该判据证明 Nat.Prime 617，也核验 5459 的门与反例。主定理的 Clear 是明确假设，以下一元算法尚未在 Lean 中消去该假设。

## 2. 有符号一元格的有限界

令 $q=|1+Ax|\mid Y$，$1\le |x|\le P^H,\ q\ge P^s|x|/2,\ Y\le P^c$ 且 $(A,Y)=1$。$a\ge1,\ d=2a+1$。取 $Az\equiv-1\bmod Y$ 即可，模 $Y^a$ 也可。$q\mid x-z$，基
$$Y^{(a-i)_+}(X-z)^i,\quad 0\le i<d$$
在 x 处皆被 $q^a$ 整除，包括重复素因子。换 z 的不同提升给同一格，因平移差含 Y，逐项二项展开可逆。判定整系数多项式是否在格中只需验 $[V^i]F(z+V)$ 含 $Y^{a-i}$，$i<a$。

等分 $[0,H]$ 为 m 窗。窗 $[u,v]$ 的第 i 列权取不小于 $\max(P^{u(i-a)},P^{v(i-a)})$ 的最小二幂，整体平移消去负指数。按未平移的列权记加权向量为 f，有 $|F(x)|\le |x|^a\|f\|_1$。行列式为 $Y^{a(a+1)/2}\prod w_i$。低半列指数和 $-ua(a+1)/2$，高半列为 $va(a+1)/2$，向上取整平均损失不足一位。经典 LLL 首向量界为 $2^{(d-1)/4}\det^{1/d}$，一范数再乘 $\sqrt d$。故充分条件严格为
$$j\left[sa-(c+H/m)\frac{a(a+1)}{2d}\right]>a+1+(d-1)/4+\tfrac12\log_2d.$$
左边的整除目标已除以 $|x|^a$。严格小于 $q^a$ 后必为零。保留全部整数根，两符号、窗口交界、重根都重乘验证。没有独立短向量假设。发现器返回的向量若不合格，必须补做有保证的约化或拒收证书，不能当作排除。参考 [Coppersmith、Howgrave-Graham、Nagaraj 的余类因子恢复](https://dominoweb.draco.res.ibm.com/reports/rc23466.pdf)，本轮的关键变化是用真实 p 得到可验证的已知模数。

## 3. 有效参数

$2n\le P^C,\ 7\le C\le8$ 时 $M\le(1/2+P^{-C})P^{C-1}$。辅助取 $Y=p,A=P,s=1,c=(C-1)/2$；主取 $Y=n,A=Pp,s=2,c=C$。两处 $\sqrt Y\le0.85P^{c/2}$，$A\ge P^s(1-1/P)$。$j\ge8$ 时由 $|x|\le(\sqrt Y+1)/A$ 得 $H=c/2-s$ 已够，且 $q\ge(1-2/P)P^s|x|$。所以可将右边 a 换为 $a/64$，因为 $-\log_2(1-2/256)<1/64$。

在 C=7.1，题给的 H 分别放到 .54、1.56，$(a,m)=(2,3),(6,6)$。括号恰为 $31/500,36/325$。用位长代替 $\log_2 d$ 的上界，原式各自从 j=89、109 足够，加强下界后从 57、56 足够。因此两格**同时自 j=57 有效**。实际 [probe.py](../tools/e3/probe.py) 采用较保守的 j≥128 与半倍范数门。若按整位分窗，取总宽 $\lceil jH\rceil$ 位，每窗最多 $\lceil jH/m\rceil$ 位，列权无需再取整，右端的一位可换成 $a(a+1)/(2d)$。辅助 5 维 2 窗自 251 足够，主 13 维 5 窗自 224 足够。

以下取 $H=c/2-s+1/100$，列出一组 j≥128 的折中值。只按 $d^3m$ 做选表参考，非机器步数。逐项有理数复核见 [probe_bounds](../tools/e3/probe_bounds.py)。

| C | 辅助维数 × 窗数 | 主维数 × 窗数 | 主格更窄的选项 |
|---|---|---|---|
|7.1|5 × 3|13 × 6|9 × 43|
|7.25|5 × 5|15 × 9|11 × 71|
|7.5|7 × 4|23 × 16|19 × 41|
|7.75|9 × 5|53 × 37|41 × 246|
|7.9|9 × 9|205 × 151|171 × 388|

**通用参数。** 取 $\eta=\min(1,\delta)>0$。主格令 $a=\lceil16/\eta\rceil,\ d=2a+1,\ m=\lceil8/\eta\rceil,\ H=2$。因 $(a+1)/(2d)=1/4+1/(4d)$，除以 a 的左括号至少 $3\eta/16-2/d>\eta/8$，右端除 a 小于 2。辅助统一 $c=7/2,H=1,a=7,d=15,m=8$。故 $j_0=\max(128,\lceil16/\eta\rceil)$ 足够。极限目标余量为 $\delta/4$（令窗宽也趋零）。这只处理给出合格 p 的分支。

**临界 8 的增长维数。** 不把常数余量硬套到固定 a。分 x 模 32，写 $x=r+32y,-16\le r<16$。先试 y=0。其余 $|x|\ge16|y|$，$1\le|y|\le P^2$。将线性式改为 $1+Ar+32Ay$，首项仍可逆，选中心 $z=-(1+Ar)(32A)^{-1}\bmod n$。仍是同一三角格，目标 $q\ge 2^4 P^2|y|/2$。取 $a=j,d=2j+1,m=2j$。左端变成
$$4a-2ja/d-a(a+1)/(2d).$$
这是从 $2ja+4a-(8j+1)a(a+1)/(2d)$ 化简得到。它大于 $2.7a$（j≥128），原右端小于 $2a$。辅助如上。故临界值也有确定性多项式恢复，32 组余类、每组 $2j$ 窗、每窗至多 $2j$ 个根。基位长、LLL、整根隔离和回代均为位长多项式。没有证明固定维可达临界，也未得到冻结步数。

**比格更早的终检。** $Y\equiv e=\pm1\bmod A$ 时 $eY=(1+Ax)(1+Ay)$，若 $Y<(A-1)^2$ 可直接清除。若 $Y\le A^3,\ A\ge4$，则 $|x+y|\le2Y/(A-1)^2<4A$。从 $(eY-1)/A\bmod A$ 得和，枚举常数种进位、恢复积并验二次判别式。辅助 p 和主 n 不会同时需要格。若 $p>P^3$ 则 $(Pp)^2>P^8$，由 $2n\le P^8$ 可直接清除主端。若 $p\le P^3$ 则可先短验辅助。三维、四维在这些短段均无必要。合数块分裂时同样适用，因为其素因子都在两方向之一。
