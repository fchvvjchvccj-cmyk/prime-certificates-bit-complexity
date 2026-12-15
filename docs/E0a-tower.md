# E0a · 双栈整数递推、局部周期与全一输入

2026-12-13。任务 `L-prime-certificates-faster-uniform-bit-race`，分支 `研究版`，起点 `R0125`。本轮证明了一种局部证据的实际生成费用，也证明了单用这两族证据无法完成终检。**尚无覆盖全部大素数的限时算法。**

## 递推能交付什么

[算术证明](../BitRace/Replay/TowerLocal.lean) 令 $x_0=x$，$x_{i+1}=x_i(x_i+c)$。固定表在 $n>5$ 的奇数上读第二位选路，在首次 $x_s\ge z$ 时停下。只有等号才命中。局部结论还适用于下表括号内的任意起点，均要求 $x\ge2,s\ge1$。

| $n\bmod4$ | $x,c,z$ | 命中后的模数 $h$ | 对每个素因子 $p\mid n$ | $h\gcd(h,n-1)$ |
|---|---|---|---|---|
| 1 | $2,0,n-1$（偶 $x$） | $2^{s+1}$ | $p\equiv1\bmod h$ | $h^2$ |
| 3 | $3,4,n-2$（奇 $x$） | $2^{s+2}$ | $p\equiv1$ 或 $-1\bmod h$ | $2h$ |

第一行用 $x^{2^s}=-1\bmod p$ 强制二幂阶，同时 $h\mid n-1$。第二行把 $x_i+2$ 写成初值 $x+2$ 的二次迹，倍增公式为 $v\mapsto v^2-2$。利用既有 PlusTrace.forces 得到素因子余类。由 $x_1+3=(x+1)(x+3)$ 及 $x_{i+1}+3=(x_i+3)(x_i+1)$ 归纳得 $h\mid n+1$，故 $\gcd(h,n-1)=2$。

[第十五轮联合模块](../tools/e0a/TowerJoin.lean) 直接导入统一制证仓库提交 `R0126` 的 RaceStreamSupply。firstLocal 和 secondLocal 给出 OrbitEnd.Local 与精确权重。interface 把从空栈执行、时钟和命中语义放在同一定理中。composite_hit 形式化验证 $527=17\cdot31$ 在第二层命中模 16，局部条件成立，仍为合数。

## E0b、E0c 和 F 接口

[入口和费用](../BitRace/Replay/TowerScreen.lean) 位于 BitRace.Tower。给定每列固定编码 $e$、后继表 $P$ 和入口 go，panel 是有限控制表。编码可用 MulDigit.codec_exists。start 证明首次越界层存在，complete 给出到后继的 Runs 及总步数。该表不预读 $b=n.\mathrm{size}$ 或 $s$。

- 从空 A、B 和小端 n.bits 开始。go 的两个布尔参数依次为第二位、是否命中。交接时输入已耗尽，A 保存有底标志的 N 列，B 是 $s$ 个 true。A 依次含 $x_s,x_s+c,z,0$ 和最低位为 1 的移动标志，各整数轨按 $KN$ 位解释。A 长 $N(4K+2)+1$。模数以分支加一元层数表示。需要原数时可从 $z$ 加回 1 或 2，实际恢复、转换布局和调用终检需另计。
- 取 $K=16384$，$M=\lfloor b/K\rfloor+1$，$N=2M$。末块允许为空。装载的每块先在 A 写一空列、B 写一数据列，再从 B 搬回 A。总步数 $L=b+3+4(4K+2)M$，含两位分派、写底标、读 EOF 和 B 空检测。低块减偏移不借位。$KN\ge 2b+1$，第一次越界的整积也放得下。
- 每次往返 $C=4(4K+2)N+4$ 步。第 $i$ 层只乘到最后一个非零块，使用 $D_i=\lceil x_i.\mathrm{size}/K\rceil$ 次往返，同扫判断上方是否全零。另一次往返比较、复位并产生下一乘数对，再花一步向 B 写 true。精确费用 $T=L+C\sum_{i<s}(D_i+1)+s$。见 [乘法表](../BitRace/Replay/TowerTable.lean)、[递推执行](../BitRace/Replay/TowerRun.lean)、[摊还证明](../BitRace/Replay/TowerClock.lean)。
- 从 $2^{2^i}\le x_i$ 得 $s\le b.\mathrm{size}$，再用 $2x_i.\mathrm{size}\le x_{i+1}.\mathrm{size}+1$ 得 $K\sum(D_i+1)+x.\mathrm{size}\le 2b+(2K+1)s$。$b\ge131072$ 时递推部分至多 $b^2/50$，装载至多 $20b$，合计 $49T\le b^2$。这是到交接为止的界。只保证大奇数入口，未把奇偶分流、证书结尾检查和停机计入。
- 本段无 toss，无新增证书位。固定输入只有一条路径，命中和未命中都照付 $T$。同输入原样重试无法提高成功率。未命中应另接后继，命中也只提供局部条件。没有把这个确定性过程记作 Coin.solve 的一位试验或 SkewGrid 的加长字试验。

## 终检的两个限制

第一，任意起点的每个命中都满足 $2^s<b$。两类权重都是二的幂，且不超过 $4b^2$。因此任取有限多项，权重的最小公倍数 $W\le4b^2$。用 $b^4\le n$ 得到 pooled、tooSmall 和 extra。

- 当 $b\ge18$ 且商枚举上限 $r\le b$，对任意辅助模数，OrbitEnd.check 均返回 false。这里 false 表示这一终检不能确认素性。
- 若加入另一组权重最小公倍数为 $W'$ 的局部证据，终检通过仍要求 $n+1<(r+1)4b^2W'+4$。继续堆同类二幂不能取代其他模数。

第二，[TowerOnes](../BitRace/Replay/TowerOnes.lean) 与 [TowerFallback](../BitRace/Replay/TowerFallback.lean) 给出整族回退。对 $n=2^b-1,\ b\ge3$，第一路要求 $4\mid n-1$，第二路要求 $n+1=y(y+2),\ y\ge3$。后者若为二幂，较小因子必须整除较大因子，进而整除 2。两路都不可能命中。

若 $b=2m+1,\ m\ge2$，则 $n-1=2(2^m-1)(2^m+1)$。三因子两两互素，任何整除 $n-1$ 的素数幂至多 $2^m+1$，平方不超过 $n-1$。joint_miss 将上轮底数 3 的结论扩到 Skewed.fallback 允许的**每个**素数 $q\le2^{21}$ 和 $K\ge16384$。这不证明所有 E3 前筛都漏过该族。

## 第十六轮的计分缺口

[独立算术模块](../BitRace/Replay/TowerSix.lean) 和 [计分联合模块](../tools/e0a/TowerCredit.lean) 对接统一制证 `R0052` 的 RaceCreditMix。firstAnchor 对第一路固定起点证明 $F=2^{s+1}$ 满足 Credit.Anchor。它使用 $2^{2^s}=-1\bmod n$ 和 Credit.root。第二路 $h\mid n+1$，不能套用该入口。

设 $b=6t+1,\ t\ge2,\ X=2^t$，仍取全一数。若 $q$ 为素数且 $F=q^k\mid n-1$，则

$$
n-1=2(X^2-1)(X^2-X+1)(X^2+X+1),\qquad F\le X^2+X+1 .
$$

对 $q\ne3$，奇素因子不会跨块。后两个因子之差为 $2X$，其积除以 $X^2-1$ 余 3。对 $q=3$，由 $4^{3t}-1$ 的三进重数给出 $F\le9t$，仍落在同一界内。于是 $F^2<2^{4t+1}$，用 Packet.lower 得 seed 的实际分数至多 $4t$，已包含次高位奖励。因此 mixed 的其余包总分至少为 $(6t+1)d-4t$。example_gap 在 $b=220729,\ d=1$ 上证明至少缺 **73577** 分。该界针对单个素数幂，没有排除其他互素证据或其他终检。

## 云端复算与边界

独立盘 `${WORKDIR}`，源码版本可用 `git log -1 -- BitRace/Replay/TowerSix.lean` 定位。沿用 [上轮环境](E0a-skew.md) 的 Lean 4.36.0 和锁定 Mathlib。已核对第十五、十六轮各自 verify 目录的 strict.sha256。两份联合模块放在运行目录顶层，分别编译。若把 TowerFallback 与 RaceCreditMix 放在一个 Lean 环境，会遇到旧 RaceJacobiStrip 和 RaceStripCriterion 的同名声明冲突。TowerSix 仅导入 Mathlib，避免混用两套依赖，尚未全库联编。

```bash
set -e
cd ${WORKDIR}
base=${WORKDIR}
root=${WORKDIR}/rootfs/opt
export PATH=$root/lean/bin:$PATH LEAN_NUM_THREADS=3
export TEMP=$PWD/tmp TMP=$PWD/tmp TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
sha256sum --quiet -c checkpoints/{Tower*,tower*}.sha256
opts=(-j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for m in Pass Reset Table Run Clock Local Write Cells Read Panel Screen Ones Fallback Six
do
  f=BitRace/Replay/Tower$m
  lean "${opts[@]}" -o "$f.olean" "$f.lean"
  leanchecker -v BitRace.Replay.Tower$m
done
lean "${opts[@]}" -o TowerJoin.olean TowerJoin.lean
leanchecker -v TowerJoin
lean "${opts[@]}" -o TowerCredit.olean TowerCredit.lean
leanchecker -v TowerCredit
python3 -B tower_cases.py
```

14 个本分支模块和 2 个联合模块严格编译、内核重放通过。57 项公理检查仅见 propext、Classical.choice、Quot.sound。日志在 logs/tower*-axioms、logs/replay-Tower*、logs/tower-cases。独立盘保留检查点、源码和日志。

[逐列复算](../tools/e0a/tower_cases.py) 在六种块宽下检查 49134 组奇数输入，命中集合为 17、23、257、527，逐一试除核对素因子。下表是列模拟和精确公式，未枚举巨大有限控制表。大例未做素性判定。

| 输入 | 位数 | 命中 | 层数 | 装载 | 往返次数 | 到交接总步数 |
|---|---:|---|---:|---:|---:|---:|
| $2^{131072}+1$ | 131073 | 是 | 17 | 2490444 | 41 | 195958801 |
| 5 开始做 16 次迹倍增 | 148139 | 是 | 16 | 2769662 | 39 | 207248394 |
| 上行加 4 | 148139 | 否 | 17 | 2769662 | 50 | 264921879 |
| 全一，整块边界 | 131072 | 否 | 16 | 2490443 | 39 | 186521319 |
| E3 全一例 | 220729 | 否 | 17 | 3890860 | 50 | 370903877 |

下一步应优先寻找可由同一遍运算同时生成、与主素数幂互素的多项局部证据，逐项证明它们约束所有素因子。模十九九阶情形仍需另外的高周期证据。未解决完整的算术接受、合数拒绝、随机重试和母题 E、F 时限。
