# E0a · 全一串的高指数证据与局部分数极值

2026-12-13，任务 `L-prime-certificates-faster-uniform-bit-race`，本地分支 `研究版`。起点 `R0048`，本轮源码 `R0049`。联编 E3 的 `R0050`、`R0051` 与第十六轮统一制证 `R0052`。命名空间 `BitRace.OrbitEnd.Credit.High`。

## 双栈出口交付了什么

对 $n=2^b-1$、$b\ge131072$，[HighDuo.exit](../tools/e0a/HighDuo.lean) 与 [Jet.exit](../tools/e0a/HighJetExit.lean) 分别在对应程序未拒绝时，给出同一 $t$ 的 Runs、$4(t+3)\le b^2$、任意 $d$ 下的两项 Good，以及模 $b$ 的完整卷积无法负担。两张表分别计时。入口为奇数首位已分派、输入 n.bits.tail、双栈空，后继为给定 J，结论中的 t 是到交接的前置费用。两版分别以 [Table.reached](../tools/e0a/HighExit.lean) 和 [Jet.reached](../tools/e0a/HighJetExit.lean) 在具体合数上同时证明放行和计分缺口。新版已在第 22 轮截住旧例。

位长试除放行给出素数 $b$。由费马小定理，$n\equiv1\pmod b$。由 E3 的 FactorGate.prime_shape，每个素因子 $p\mid n$ 都满足 $p=2ib+1$。所以模 2 和模 $b$ 都可双计。模 $b$ 的轨道阶为 1，子群指数为 $b-1$，超过[上轮的必要界](E0a-index.md)。此结论沿用现有前端，无须再算完整卷积。它是出口处成立的数学事实。程序没有另写一份 b 或分数，也没有为下游重新装载、终检或停机付费。该论证只适用全一分支。

## 已知一个素因子时如何查漏

[HighPool](../tools/e0a/HighPool.lean) 对任意 $n\ge1,d>0$ 和一个已知素因子 $p$ 证明，每项有效证据的素模数 $h$ 都整除

$$G=\gcd(n^{2d}-1,p^{2d}-1).$$

若素数表 U 的乘积的某次幂被 G 整除，就已覆盖所有可能的 h。再检查 $p\bmod h$ 是否出现在 $n^i\bmod h$、$0\le i<2d$ 中，未出现的项剔除。保留项在 $n^d\equiv1$ 时取双计，其余取单计。利用严格升序对照表求和即得上界。表可含冗余项，完全性只用整除检查，不依赖搜索程序。

[HighFull](../tools/e0a/HighFull.lean) 穷举小素模数上的非零余类，满阶时可直接给出全部素因子的轨道。[HighOrder](../tools/e0a/HighOrder.lean) 证明一般的充要条件。若 $r=\operatorname{ord}_h(n)>0$，则 Restriction 等价于每个素因子 $q\mid n$ 都满足 $q^r\equiv1\pmod h$。再要求 $r\mid2d$，双计时还需 $r\mid d$。只检查已知的一个素因子通常不够。G、试算因子和表是离线证明工具，不作为机内免费输入。

## 两例的最高分

下表给出所有有效、模数严格升序的局部包的最高总分，未加入主素数幂。单值均有达到该分数的表及普遍上界。两个数用“或”连接时，两种分支的充要条件见表后。详见 [HighTable](../tools/e0a/HighTable.lean)、[HighNine](../tools/e0a/HighNine.lean)、[HighJet](../tools/e0a/HighJet.lean) 和 [HighJetExit](../tools/e0a/HighJetExit.lean)。

| b 与已知因子 p | d=1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 150827，25640591 | 36 | 38 | 38 | 40 | 39 | 46 | 36 | 44 | 38 或 49 | 44 | 40 | 52 |
| 149197，49831799 | 36 | 36 | 36 | 36 | 39 | 36 或 41 | 36 | 40 | 40 | 42 | 40 | 36 或 46 |

- 第一行取高值当且仅当每个素因子模 3061 的十八次幂为 1。模 3061 的输入阶为 18，该项只计 11 分。
- 第二行两格一起取高值当且仅当每个素因子模 37 的十二次幂为 1。输入模 37 余 14，阶 12。第六列单计 5 分，第十二列双计 10 分。
- 两个条件均未判定。云端另试 $1\le i\le10^6$、$ib\bmod4\in\{0,3\}$ 且 $2ib+1$ 与 3 至 31 的奇素数互素的候选，核对 $2^b\bmod(2ib+1)$。两例各只看到已知因子，见 logs/high-extra。此探索未作为 Lean 前提。

## 加回一项主素数幂

[HighAnchor](../tools/e0a/HighAnchor.lean) 与 [HighBlocks](../tools/e0a/HighBlocks.lean) 把 $n-1$ 分成互素块。任意 $q^k\mid n-1$（q 为素数）只能整除其中一块，$k=0$ 单独处理。核验各块平方小于 $2^t$ 后，seed 分数严格小于 t。无需各块本身为素数。

- 旧例令 $X=2^{5801}$。取 $(X^{13}-1)/((X-1)8191)$、$(X^{13}+1)/((X+1)2731\cdot150827\cdot2004175889)$ 和剩余商，三块位长为 69600、69553、11676。取 $t=139199$。
- 新例令 $X=2^{12433}, m=13\cdot249903301$。五块为 $(X^4-X^2+1)/m,6m(X^2-1),X^2+1,X^2+X+1,(X^2-X+1)/3$。位长为 49701、24901、24867、24867、24865。取 $t=99401$。

设 $D=bd-\mathrm{points}(\mathrm{seed}(q^k))-\mathrm{total}(L)$。小周期用上表，更大周期用 [factorBound](../tools/e0a/FactorCredit.lean) 的 $2^{\mathrm{total}(L)}<p^{3d}$。对全部正整数 d，得到

| b | 主项分数上限 | D 下界 |
|---|---:|---:|
| 150827 | 139198 | $11593+150749(d-1)$ |
| 149197 | 99400 | $49761+149116(d-1)$ |

即使忽略主项与其他项的互素限制，仍无法达到第十六轮门槛。两例均为合数，计分不足符合可靠性要求。这里度量了具体差距，未证明机器必须耗尽预算，也未限制后续双侧 CRT、多个对齐主项或其他拒绝算法。

## 云端复验

独立盘目录 `${WORKDIR}`，Lean 4.36.0，Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。11 个联合模块从 tools/e0a 上传到目录顶层。依赖上轮 IndexBill、FactorCredit、FactorOdd。使用 E3 已重放的隔离目录，避免不同版本同名依赖冲突。先核对 work24、work25 的 checkpoints/verified 及对应隔离目录 SHA256SUMS。最终检查点 checkpoints/combined-high.sha256 的 SHA256 为 `原校验值已省略`。

```bash
set -e
d=${WORKDIR}
root=${WORKDIR}/rootfs/opt
export PATH=$root/lean/bin:$PATH TMPDIR=$d/tmp TEMP=$d/tmp TMP=$d/tmp XDG_CACHE_HOME=$d/cache XDG_STATE_HOME=$d/state LEAN_NUM_THREADS=3
cd $d
e3=${WORKDIR}
opts=(-j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
sha256sum --quiet -c checkpoints/combined-high.sha256
sha256sum --quiet -c checkpoints/{High*,high-*}.sha256
for m in HighDuo HighPool HighFull HighOrder HighTable HighNine HighAnchor HighExit HighBlocks HighJet HighJetExit
do
  lean "${opts[@]}" -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean "${opts[@]}" tmp/hi/HighAudit.lean
python3 -IB high_cases.py
```

11 个模块严格编译和内核重放通过，46 个定理的公理检查仅见 propext、Classical.choice、Quot.sound。日志 logs/strict-High*、logs/replay-High*、logs/high-axioms。未全仓重编。[独立脚本](../tools/e0a/high_cases.py) 对 3 至 199 的合数在 d=1、2 做 642 次逐因子对照，复核两组分块、24 行计分、两例边界之前的整除检查，记录于 logs/high-cases。

logs/live-high 与 logs/live-index 一致。report 同参数因缺少 gh 失败，见 logs/report-high。
