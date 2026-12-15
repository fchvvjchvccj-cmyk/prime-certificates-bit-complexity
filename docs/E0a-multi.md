# E0a · 共用两个底数的多主因子判据

2026-12-13，任务 `L-prime-certificates-faster-uniform-bit-race`，分支 `研究版`，起点 `R0067`，源码 `R0068`。联合模块命名空间 `BitRace.OrbitEnd.Multi`。使用统一制证组 `R0069` 的 Feed、Lucas 组 `R0070` 的 LucasFork 和[上轮](E0a-high.md)的 E3 依赖。所有费用均以双栈指令数计。

## 选定同一个素因子

[MultiRows](../tools/e0a/MultiRows.lean) 每行有素数 $q$、自然数 $j$、独立的 $x$，令 $f=q^{j+1}$。要求 $n\ge2$、$f\mid n-1$、$x^f=1\pmod n$。对所有行取

$$D=\prod (x^{f/q}-1)\pmod n,\qquad F=\operatorname{lcm} f.$$

same 证明 $D\ne0$ 当且仅当存在同一个素因子 $p\mid n$，使每行差值模 p 都非零。沿用 Inline.detect 对 D 的加法阶取素因子，再用每行自己的顶层等式和 Inline.leftPass。即使 n 含重因子也成立。每行的阶迫使 $f\mid p-1$，所以 $F\mid p-1$。重复素数只保留最大幂。若 $F>1$ 就得到 Credit.Anchor。再接 mixed 时要求所有 Good 包的模数与 F 互素。逐项非零只说明各自存在，不能代替乘积测试。

## 两个公共底数

[MultiIssue](../tools/e0a/MultiIssue.lean) 取 $1\le g,h<n$，每个 q 在 $g^{(n-1)/q}\ne1$ 时选 g，否则选 h。对所选底数 a 令 $x=a^{(n-1)/f}$。在素数 n 上，只有 g 和 h 都落入该 q 的坏集合才会漏掉 q。因 $x^{f/q}=a^{(n-1)/q}$，同 q 的全部重数共享选择。

[MultiDensity](../tools/e0a/MultiDensity.lean) 对任意有限组整除 $n-1$ 的目标素数证明

$$\#\{(g,h)\text{ 同时覆盖所有目标}\}> (n-1)^2/2.$$

单个坏集合由多项式根数限制，坏对至多 $(n-1)^2/q^2$。对奇素数从小到大归纳，相邻至少差 2，利用 $(q-1)(q+1)\le q^2$ 得奇项总和严格少于四分之一。q=2 单独至多四分之一。只用并集上界，不假设不同 q 的事件独立。

[MultiWindow.fraction](../tools/e0a/MultiWindow.lean) 使用 $z=g+nh$。对奇素数 n、合法的目标幂、$F>1$ 且分数门通过时，$2b$ 位整数中严格超过八分之一解码为上述好对并通过判据，其中 $b=n.\mathrm{size}$。利用 $2^b\le2(n-1)$ 和编码单射。这里没有实现随机读位和重试，不能直接套用一位 Coin 的时钟。计数本身不保证给定输入已有足够的已知因子。

## 全一数的额外八分

[MultiMargin](../tools/e0a/MultiMargin.lean) 对 $n=2^b-1$、共同周期 $d=1$，有效素模数 h 整除 $n-1$，每个素因子均模 h 余 1。可将所有互素包的模数乘入主项，记作 M。含主项的总分 S 满足 $2^S\le M^2$。

[MultiOrient](../tools/e0a/MultiOrient.lean) 假设 b 为不小于 3 的奇数，n 为合数。取主项所见证的素因子及其互补因子，二者都模 M 余 1。由 2 是模该素因子的平方及 $n\equiv7\pmod8$，两因子中至少有一个模 8 余 1。又 $4\nmid M$，交换次序后必有正整数 i、y 满足

$$n=(4iM+1)(yM+1).$$

[MultiScreen](../tools/e0a/MultiScreen.lean) 用模数 8、5、7、11、13、17、19、23、29、37、47、61，对每个 $iy<2^s$ 检查是否至少一个模数排除了 M 的全部余类。若均能排除，则 $2^{S+s+2}\le 4iyM^2\le n<2^b$。因此 $S+s+2\ge b$ 可判素。s=0 无需检查，s=6 只需检查 $iy<64$，门槛降低 8 分。并非所有输入均能降低 8 分，例如 b=11 时 $2047=89\cdot23$。

[MultiGap](../tools/e0a/MultiGap.lean) 对 149197 位 Jet 边界与 150827 位 Duo 边界均证 s=6 的排除成功。任意满足 Anchor 的合并主项，配互素的 Good 包，$d=1$ 时离原门槛至少差 9 分，离新门槛至少差 1 分。单主素数幂时仍有[上轮更强的特例界](E0a-high.md)。对 $d>1$，若已知素因子 p 且 $6p.\mathrm{size}\le b$，缺口至少 $(b-6p.\mathrm{size})(d-1)+2$。这些结论没有给出全域合数拒绝时钟。

## 末乘循环、装载与固定窗口

1. [MultiLoop](../tools/e0a/MultiLoop.lean)、[MultiVerify](../tools/e0a/MultiVerify.lean) 对任意正列数 N，在固定 K 的同一有限控制表中反复调用 Feed.Stream.onward。A 为首帧，B 存余下的帧，每帧之后一位标志，真为继续，假为结束。各差值可带独立单位缩放，代表小于 $2n$。要求 n 奇且 $4n\le(2^K)^N$。r 行、$m=r-1\ge1$ 时，从合法帧到验证停机为 $m(T+1)+2$，含验尾。真假同价，T 为 Stream.time，即 $(12K+8)N^2+(3K+6)N+1$。Ready、来源和缩放等前提仍须由上游保证。
2. [MultiClock](../tools/e0a/MultiClock.lean)、[MultiLoad](../tools/e0a/MultiLoad.lean) 从空栈逐位写定值帧，额外 $r(W+1)+m$ 步，$W=(3K+2)N$。写入表依赖帧内容，只是固定实例的实际装带证明，不能据此免去动态生成。K=16384、四行时，九列总计 50874513，十列 62425715。
3. [MultiGuard](../tools/e0a/MultiGuard.lean)、[MultiFork](../tools/e0a/MultiFork.lean) 在固定 K、N、两组目标行下，从 A 上一份含 z、n 的标准三轨帧开始。由 LucasFork 读取输入，按表为每行选择底数、生成见证、检查顶层等式和门槛，再写两组差值积。非法时第一组置零。B 和 A 的结果直接接 Feed.Stream.halt。这里只用主项本身的分数，另允许全一输入的八分减免。验尾及停机计入，真、假均为 $3W+1+T+2$ 步，证明少一步返回 none。该表的函数包含两组内的全部算术，按固定窗口有限控制存在性计价，没有物化巨表或给出任意 N 的统一生成器。

| K=16384，列数 N | 从打包帧到验证停机 | 范围 |
|---:|---:|---|
| 9 | 17695480 | 只保证装得下的 z |
| 10 | 21627804 | 同上 |
| 16 | 53479620 | 131072 位输入可容纳完整两底数编码 |
| 19 | 74714160 | 149197 位输入可容纳完整两底数编码 |

LucasFork.addresses 对 $N\le12$ 的地址比较不能移到 16 或 19 列。表中均未计从外部读入 n、产生 z、首帧装载、目标因子分解和重试。统一制证第二十轮的外壳使用另一种配方，尚未联编。

## 正例和反例

[MultiCases](../tools/e0a/MultiCases.lean) 与 [MultiWindow](../tools/e0a/MultiWindow.lean) 直接检查两个例子。

- $n=2^{31}-1$，目标 2、9、7、31。3 漏掉 q=3，19 漏掉 q=2，合用得 $F=3906$，23 分加 8 恰达 31。Cases.prime 由新门槛证明素性，未预设 n 为素数。K=16，固定三列四行装载到停机 6501 步。四列动态版从 $z=40802189296=3+19n$ 的输入帧开始，4020 步恰停，4019 步无结果。
- $3565=5\cdot23\cdot31$，三行底数分别为 3564、346、156，目标为 2、3、11，F=66。分数已够，各行非零且头两行之积非零，最后一乘归零。没有共同素因子。K=16，固定单列装载到拒绝 669 步。

## 复验

独立盘 `${WORKDIR}`，Lean 4.36.0，Mathlib 沿用上轮锁。已复核上轮 combined-high、race-feed-1213 的 strict 及 lucas-twentythree-20261213 的 final 检查点。将这 15 份 Lean 和 [multi_cases.py](../tools/e0a/multi_cases.py) 放在运行目录顶层，复用上轮的 high_cases.py。最终检查点 checkpoints/combined-multi.sha256 共 32 项，SHA256 为 `原校验值已省略`。

```bash
set -e
d=${WORKDIR}
root=${WORKDIR}/rootfs/opt
export PATH=$root/lean/bin:$PATH TMPDIR=$d/tmp TEMP=$d/tmp TMP=$d/tmp XDG_CACHE_HOME=$d/cache XDG_STATE_HOME=$d/state LEAN_NUM_THREADS=3
cd $d
e3=${WORKDIR}
opts=(-j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
sha256sum --quiet -c checkpoints/combined-multi.sha256
sha256sum --quiet -c checkpoints/{Multi*.verified,Multi*.sha256,multi-*.sha256}
for m in MultiRows MultiLoop MultiVerify MultiDensity MultiIssue MultiMargin MultiOrient MultiScreen MultiClock MultiLoad MultiCases MultiGap MultiGuard MultiFork MultiWindow
do
  lean "${opts[@]}" -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
lean "${opts[@]}" tmp/hi/MultiAudit.lean
python3 -B multi_cases.py
```

15 个模块严格编译、内核重放通过，日志 logs/strict-Multi* 和 logs/replay-Multi*。logs/multi-axioms 中 71 项定理仅见 propext、Classical.choice、Quot.sound 或无公理。未整仓重编。logs/multi-cases 的独立计算遍历 3 至 99 的奇数，共 161700 个底数对，65892 对满足全部顶层等式，24 个素数中最低成功比例为 64%，出现于 31。该样本比例不用于一般证明。

report 因云端缺少 gh 失败，见 logs/report-multi。
