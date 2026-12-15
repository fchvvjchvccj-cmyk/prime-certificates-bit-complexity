# E3 · 一次双栈往返更新两步

2026-12-13，第 25 轮。接续[双轨筛](E3-duo-gate.md)，本地分支 研究版，基线 `R0174`，源码提交 `R0051`。命名空间 `BitRace.Replay.Composite.JetGate`。

## 结论

对全一数 n=2^b−1，记 s=size(b)，g=b mod 4。先试除位长，命中时无需进入动态因子筛。若 b≥8 是素数，新程序对 k=1 至 2s+5 的每轮检查两个候选 2ib+1，分别取 i=4k−g 和 i=4k。每轮任意一个整除 n 即拒绝。

[JetFloor](../tools/e3/JetFloor.lean) 的 `exact_screen` 证明，拒绝等价于存在严格小于 F 的素因子。沿用上一轮基于模八的素因子分类和两条轨道。新旧边界满足

```text
F(b) = 2(4(2s+6)−g)b+1 = F旧(b) + 8(s+2)b
```

`preserves` 保留原有全一串命中。[JetCompare](../tools/e3/JetCompare.lean) 的 `faster` 对 b≥131072 给出逐输入费用比较。只要 i 和 j 分别是上轮和本轮的合法停轮，就有 price(b,j)<DuoGate.price(b,i)。这个结论包含新增命中、原本就能命中和两边都放行三种情况。它只比较位长试除通过后的因子筛，合数位长依然跳过此项。普通奇数仍走三项门。

## 程序与时钟

[JetPipe](../tools/e3/JetPipe.lean) 把两个列更新器前后相接。第一步产生的列立即交给第二步。第二步的减法选择由上一趟预演得到。第一趟开始时余数为零，两条半模数均大于 1，前两次的选择均为假。

同一趟还用第二步输出的列，对下一步两条轨道的四种减法选择分别预演，预演只保留控制状态。整列处理完毕后按两条实际比较结果选择正确状态，得到再下一步的减法选择，以及是否只剩一步。首尾不需要猜测或验证外部证书。这个构造增大了有限控制表，未物化地址表，未证明符合其他方案的固定地址预算。

[JetCore](../tools/e3/JetCore.lean) 和 [JetCycle](../tools/e3/JetCycle.lean) 证明真实双栈程序执行两步、尾部单步和写回。偶数终点直接退出，不依赖越界预演。奇数终点只写回一个尾位。末轮每次真实更新写回一位，总计 b 位；若该轮才命中也要收费。

[JetRound](../tools/e3/JetRound.lean) 和 [JetRun](../tools/e3/JetRun.lean) 证明大位长每逢奇数轮才推进标记，偶数轮只换模。原有 W=2s+3 列足以容纳扩展后的候选。b<8 时沿用逐轮推进并关闭因子命中。工作区仍为每列六个数据位加一个标志位。

[JetTest](../tools/e3/JetTest.lean) 从全一输入装载到清栈给出费用。对 b≥8，令 j 为首个命中轮或最后一轮。精确增量为

```text
A(b,j) = 33b + 14s − 16 popcount(b) + 23
       + j (⌈b/2⌉+1)(28W+4) + [j=2s+5] b + 7W + 2
```

[JetBound](../tools/e3/JetBound.lean) 证明两边跑满时新表更快，也证明所有命中均有真因子。对旧表提前命中的输入，候选次序保持不变，新表每轮少做往返，且无需在旧末轮重建输入。结合完整扫描界得到上述逐输入结果。

[JetInstall](../tools/e3/JetInstall.lean) 计入读入、位长试除、清理和停机。已安装前端拒绝时，b≥131072 仍有 4(t+3)≤b² 和 t+3<V(b)。`compiled` 在给定地址等价和入口编号的条件下核对最小燃料。[JetCoin](../tools/e3/JetCoin.lean) 和 [JetReduced](../tools/e3/JetReduced.lean) 保持旧证书入口与阈值，保留同一字的后继费用。`solve` 仍依赖后端安全性、素数活跃路径接受及其费用上界、剩余两类合数的时限。E0a 的制证分数缺口没有用作拒绝条件。

## 回归与新边界

[独立脚本](../tools/e3/jet_checks.py) 逐步核对预演选择，用独立模幂核对最终余数。对 2 至 512 的位长核对循环，对其中 b≥8 的素数位长穷举边界以下的因子。另检查 17 至 256 各二进制指数区间两端的完整扫描费用。表中 t 由公式复算，试除趟数由商和得到，不是逐条展开地址表。

| b | 首次命中因子 | 轮数 | 旧筛 A | 新筛 A | 前置 t |
|---:|---:|---:|---:|---:|---:|
|131072|位长因子 2|0|0|0|20578798|
|131073|位长因子 3|0|0|0|33336870|
|147503|295007|1|166532421|85701325|606739517|
|147709|5908361|5|814325603|409605683|931434739|
|150827|25640591|22|3476585772|1823384177|2357143809|
|149197|放行|41|3439014272|3357298704|3884816840|
|220729|位长因子 103|0|0|0|274229182|

`previous_round`、`previous_cost` 和 `previous_rejected` 证明上轮 150827 位样本在第 22 轮命中，新增 A 为 1823384177，在读证书前按时拒绝。表中 t 再加 3 得回归复算的拒绝总费。

[JetExample](../tools/e3/JetExample.lean) 的 `counter` 和 `sharp` 给出 b=149197 为素数，n 是合数，最小素因子 p=49831799=2·167b+1 恰为新 F(b)。内核逐项排除了 1 至 166 的全部指标。n 与 111546435 互素，固定小素数筛放行。

[JetOrbit](../tools/e3/JetOrbit.lean) 的 `no_exit` 针对 K=16384，N=10。标记 19、27 的真实解码值模 p 分别为 14524435、4903629。两个平方值均不为 1，分别将平方值提升到 24915899 次幂均得 1，故从两个解码值开始连续平方均不会遇到正负一。

[JetDeadline](../tools/e3/JetDeadline.lean) 的 `example_reached` 保留位长试除的实际往返次数、首位和任意后缀。V(149197)=14840381830，五列段 C₅(2500)=12289044040，单段余量 2551337790。只计 2b+A+9 已需 3357597107 步。对已安装分支，若 M≤149197，观察器放行，且该首位的 T.steps 至少为上述五列段费用，则 `example_excess` 给出整条路径至少超时 806259317 步。保守下界未用位长试除及装载的正费用。没有断言所有后端都必须执行这段，也没有给出无界漏筛素指数族。

## 复验与续算

云端独立数据盘工作目录 `${WORKDIR}`。沿用上轮同版 Lean 4.36.0、Mathlib 和验证库。开发期修正了回程化简、控制状态推断和数值位宽等问题，再在独立目录整组重编。

```sh
set -eo pipefail
cd ${WORKDIR}
export TEMP=$PWD/tmp TMP=$PWD/tmp TMPDIR=$PWD/tmp XDG_STATE_HOME=$PWD/state XDG_CACHE_HOME=$PWD/cache
cd work25
p=${WORKDIR}/rootfs/opt
export PATH=$p/lean/bin:$PATH LEAN_NUM_THREADS=4
bash tools/e3/jet.sh ../work24/logs/duo.build/lib
python3 -IB tools/e3/jet_checks.py
```

正式重放会话为 `e3-jet25a`。重编脚本为每次运行创建新目录，每完成一个模块就原子写入一份校验清单。15 个模块在严格选项下编译并由 leanchecker 重放，82 项公理检查通过，允许的依赖为 propext、Quot.sound、Classical.choice。未重编协作仓库全库。

归档 `e3-final25-R0051.tar` 的本地及云端 SHA256 均为 `原校验值已省略`。解包至 verified25 后比对全部 17 个文件和隔离编译的 15 份源码副本，重新运行回归，输出逐字节一致。检查点 `${WORKDIR}/checkpoints/verified` 共 40 项，SHA256 为 `原校验值已省略`。在 work25 复核已有结果可运行

```sh
sha256sum --quiet -c checkpoints/verified
(cd logs/jet.fXOkM4LO && sha256sum --quiet -c SHA256SUMS)
```
