# E3 · 多项等距筛与一位抽样的逐路径限额

2026-12-13，接续 [ShapeTest](E3-shape.md)。命名空间 `BitRace.Replay.Composite.ShapeTest.Power`。本轮给出两张表上的独立结论。多项筛可以替换原 E3 等距门。全一数的后端时钟使用协作版 `R0180` 的原三项门，没有将两张门的开销相加。尚无全域 E3。

## 1. 从余数条件改为精确幂测试

记 b 为位长，r 为 1 的个数，h 为相邻 1 的间距。对等距的 n=rep h r，若 2≤r≤256，新程序恰在「r 为素数且存在 a 使 h=r^a」失败时拒绝。这是素性的必要条件，放行不意味着素数。两项沿用二幂检查，超过 256 项保留 ShapeTest。协作版已有三项 729 进制特例。本轮对 3 至 256 项用同一套参数化证明。

- [PowerDigit](../tools/e3/PowerDigit.lean) 取 d=r−2，R=r^8≥256。设 g=h−1。当 g≥R 时，g+1 是 r 的幂当且仅当 g mod R=R−1 且 ⌊g/R⌋+1 是 r 的幂。最高位只查 0 至 8 次幂。
- [PowerWalk](../tools/e3/PowerWalk.lean)、[PowerVote](../tools/e3/PowerVote.lean)、[PowerPath](../tools/e3/PowerPath.lean) 每轮把每段的活动零位数整除 R。任意余数不一致立即放行，所有段确证等长后才允许拒绝。原数列保持不变。
- [PowerRuns](../tools/e3/PowerRuns.lean)、[PowerPreview](../tools/e3/PowerPreview.lean)、[PowerTable](../tools/e3/PowerTable.lean)、[PowerSystem](../tools/e3/PowerSystem.lean) 从原奇数入口读带，复用低字节摘要。低字节不同或各段均不足 256 时直接决定。其余情况由项数选择有限状态表。状态类型有限，未枚举巨大地址表。
- [PowerFrozen](../tools/e3/PowerFrozen.lean) 和 [PowerReach](../tools/e3/PowerReach.lean) 给出 `power_insert_guard`、`power_compiled`、`power_fallback`、`power_charge`、`rep_test`、`dominates`、`covers_patch` 与 `fixed_family`。对大于 1 的输入保留原筛及每个合规固定补筛的全部命中。素数上的接受字不变。1 单独拒绝。

读入后实扫 j≤⌈size(b)/8⌉ 轮。j=0 时前置费 t=2b，否则 t=2b+8(b−1)+5+j(12(b−1)+4)。对任意证书，命中费用为 t+3，b≥131072 时不超过 b²/2048 且严格小于 V(b)。未命中为 t+2 加原后继树的逐字时间，素数每次尝试少 t+1 的信用。新旧程序的扫描次数不保证单调。

| h | b | 旧模 19 版 | 新程序 | 含停机或一步后继 |
|---:|---:|---|---|---:|
|124659|249319|拒绝|拒绝|8476830|
|118827|237655|放行|拒绝|8080254|
|2354697|4709395|放行|拒绝|160119414|
|177147|354295|放行|放行|12046014|

这四个三项例子均实算两轮。回归脚本按公式复算，未在普通硬件展开整个有限控制表。小于 65536 的 32767 个大于 1 的奇数中两版都命中 35 个，无误拒素数。另核对 254 种项数的幂边界、高位不同的段和 1000 个随机输入。

## 2. 同一合数上的两个真实标记

[PowerOnes](../tools/e3/PowerOnes.lean) 和 [PowerScale](../tools/e3/PowerScale.lean) 令 n=2^b−1。奇合数 b>256 时 n 也是奇合数，位长 b，绕过多项筛和协作版三项门。若 b 通过底数 2 费马测试，则 b 整除 2^(b−1)−1，恰是 n−1 的奇部，故 n 也在奇部通过底数 2 强测试。

对任意给定正模数 m 和任意下界 B，取充分大的 k，h=19·3^(k+2)，b=1+2^h+2^(2h)。原三项反例在这里用作位长。b 和 n 都能避开至 B 的试除，且 n 与 m 互素。理由是若素数 p 整除 n，2 模 p 的阶同时整除 b 和 p−1，阶不可能为 1。b 和 n 都通过底数 2 强测试。

蒙哥马利缩放为 2^E，E=K·N，N=⌊(b+K+1)/K⌋。对两个原标记 x=19、27，若低阶门拒绝，由单位性消去 x，得到 x^12≡2^(12E mod b) mod n。两边均严格小于 n，奇数 x^12>1 不可能是二幂。此处使用的正是 `Frame.reject` 的十三次幂比较，未假定合数上的素域等价式。

[PowerRoute](../tools/e3/PowerRoute.lean) 和 [PowerFamily](../tools/e3/PowerFamily.lean) 连接原 `Coin.backend` 和 `Scout.sieve`。在正确安装、表参数满足要求的前提下，`account` 核算未命中三项门和同帧观察器的路径。空串为 label+3，首位 c 后接任意尾串时为 H=label+9+Engine.pack 加低阶放行后实际执行的 T.steps。全一族 j=0，故空串恰为 2b+3。两种首位都放行，后继从 A 栈的 Frame.ready、B 栈空、整数带空的布局接管。尾串不减少费用。`deadline_iff` 证明有长度上限的全部证书时限等价于两条 H+T<V 不等式。`frozen_path` 在后端安全及入口地址正确时给出拒绝、空输出和少一步燃料不停止。

[PowerLimit](../tools/e3/PowerLimit.lean) 证明 K≥16384、b≥8K 时，K·H≥100b²+133Kb。结合 3V≤2b²+24b 得到每个活跃字的必要条件

    3K·T + 300b² + 375Kb < 2Kb²。

若后端确实支付了 r 次每次 (20K+8)N+4 步的全宽往返，则还必须有 30(r+5N+6)<b。其他布局须使用自己的费用，不能把此处的 r 当成任意模乘数量。

## 3. 直接连续平方的反例及五列费用

[PowerPeriod](../tools/e3/PowerPeriod.lean) 取 q=2550183799。q 整除 2^103−1。对 x=19、27，Lean 用二进制模幂验证 x^206 模 q 不为 1，但将其再升至奇数次幂 1275091899 后为 1。当 103 整除 b 时，q 整除 n，任意二幂缩放在 206 次幂后消失。若缩放值在某次平方后为正负一，再平方必得 1，迫使 x^206 模 q 的阶既为奇数又整除二幂，矛盾。未假定 q 素，也未给机器额外因子。

[PowerExample](../tools/e3/PowerExample.lean) 的 `sample`、`forever`、`example_clock` 给出 b=220729=103·2143 的实例。b 的底数 2 奇部投影为 1。取 K=16384、M=131072、m=111546435。两个标记均通过观察器与低阶门。N=14，H=359558201，V=32481640901，严格时限下每字最多再付 32122082699 步，若全部用于上述全宽往返则最多 7001 趟。

按主仓库 `R0190` 的 LucasSegment.fromFocus、LucasCache.total 与 LucasWatch.flags 复算，连续平方段不提前退出时，令

    C₅ = 10(3K+2) + ⌈LN/2⌉·((12K+8)(N−5)+4) + L。

其中已计段内控制位消耗。另收换帧 (14K+8)N+4=3211380 和写带 L。L=3188 时 C₅=39489727896，H 加上述费用为 39852500665，超出 V 共 7370859764。只留这一个段时 L=2592 总价 32469945217，L=2593 总价 32482332055。此为按费用式复算的限额，尚未连接 LucasSegment 的实际控制地址与 Coin 整机。

[PowerFive](../tools/e3/PowerFive.lean) 的 `barrier` 证明更一般的限制。对所有固定 L 满足 9L>K，取 b=103^i 充分大，使 b≥45LK。n 能绕过 m=111546435 的观察器和两种结构门。两个标记均活跃，任意次直接平方都不能触发正负一早退。满足 Coin.Fallback 的后端在这些输入上的每字费用必须严格小于 C₅，故不能固定执行这种完整段。K=16384 时覆盖 L≥1821。此族只要求指定观察器放行，没有宣称 b=103^i 通过底数 2 测试。第 2 节任意固定模数的族也未断言永久避开正负一。

给 E0a 和 E0c 的建议是对全一输入先检查位长，对 b 含 103 的情形可在读带时记 b mod 103，单独保留 b=103。这个补筛尚未编译。更一般的情形需要计入首投影、跨模数汇合、错误装载和最迟失败出口。先作其他投影、改动底数、利用截短分支或换用并行卷积时，不能直接套用五列段下界。尚未证明 Parallel.run 的装载前提或同一完整候选的全域 E3、E2、F。

## 4. 复验与交接

本地基线 `R0191`，E0a 仅只读参考。通过 GitHub API 读取 协作快照 的源码。`peer/` 中保留该版 BitRace 与 lean 源码、工具链和依赖锁。[power_peer.py](../tools/e3/power_peer.py) 按此版行号抽取用到的声明和证明，改用上轮已编译的基础依赖，生成 PowerTri、PowerScout、PowerCoin。只重编了相关声明，未合并分支或重编整份协作快照。Lean 4.36.0，Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。

独立盘工作目录 `${WORKDIR}`。研究台 CLI 默认站点证书不匹配，使用 GOLDBACH_SITE=https://www.goldbach.tech 重新 prepare，和 ../logs/prepare 逐字节一致。下列命令在 work21 执行。[power.sh](../tools/e3/power.sh) 为每次复验新建目录，逐模块记录摘要。[power_checks.py](../tools/e3/power_checks.py) 依赖前轮 shape_checks.py。

```sh
set -eo pipefail
export TMPDIR=$PWD/../tmp TEMP=$PWD/../tmp TMP=$PWD/../tmp XDG_CACHE_HOME=$PWD/../cache XDG_STATE_HOME=$PWD/../state
bash tools/e3/power.sh ../work20/logs/phase20/beyond.build/lib
python3 -B tools/e3/power_checks.py
```

最终代码提交 `R0192`。18 个新增模块和 3 个协作声明模块通过严格编译和 leanchecker 重放。新增模块 92 项定理公理审计通过，白名单为 propext、Classical.choice、Quot.sound。回归见 `logs/regression-final`，逐模块记录及检查点见 `logs/power.41ZPegE8/steps/`。归档 `e3-final21.tar` 两端 SHA-256 均为 `原校验值已省略`，21 个文件与实际运行源码逐字节相同。检查点 `checkpoints/verified` 共 42 条，SHA-256 为 `原校验值已省略`。复查原记录使用以下命令。

```sh
sha256sum --quiet -c checkpoints/verified
(cd logs/power.41ZPegE8 && sha256sum --quiet -c SHA256SUMS)
```
