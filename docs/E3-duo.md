# E3 · 双雅可比首零退出与短字覆盖极限

本轮在 `BitRace.Replay.Composite.DuoStop` 下复用主仓第八轮 RaceDuo，经 E0a 的 `R0072` 接入。以下结论限于所列判据和排程。

## 哪一步可以退出

原 `Duo.openWord` 容许符号积为零。若 `Duo.check` 接受，可靠性给出素数。在这个域中零符号迫使底数为 ±2，所有偶阶迹等于 2，与包中要求差值可逆矛盾。`nonzero`、`preserves` 因而允许第一个零符号立即退出，第二个符号也只需在积为 −1 时放行。这个改写保留每个字的布尔答案。不能无条件加到独立的 Half 判据上。

`marked` 处理实际前筛通过的字。令 X 为标记数，R 为原 Montgomery 基数，δ 为 2R 模 n。R 是奇模数下的可逆平方，计算 X−δ、X+δ 的标准余数即可得到解码后 a−2、a+2 的两个符号。首零只调用一次。若零符号对应余数严格介于 0 与 n 之间，`integer` 已能拒绝整数。余数为 0 本身只能拒绝这个字。

## 同一路径的实付条件

* `DeepHalf.constructWith` 在选出 p、v 后再扩展指数，使有限系数同时可用。`family`、`selected` 对任意预定正轮模数 W 给出无界合数，八类均有通过真实前筛的单位字，适用于任意 Octant 目标函数。自动三幂提取满足余因子门槛，各个整除 n−1 的指数均不命中 ±1。
* 两个候选标记数相差 LY，Y 是三幂。减去 δ 后的两个最大公因数之积至多 Ln，故其中一个的平方至多 2^⌊b/8⌋ n。两者都模 p 命中 2R。选出的字经旧门放行，新门第一符号就给出真因子存在的证据。该路径不再收模幂费用。
* `many` 给二进制符号递推的实做更新数 j 下界 7b ≤ 16j+8。`Segment.height` 和 `Crossings.cost` 从栈指令证明，若每次更新都含一个互不重叠的片段，两栈高度之差改变量的绝对值至少 2b，则实付至少 2bj。`limit`、`no_full_scan` 将它同 ExactRace 的剩余时限比较，允许任意固定加性余量。局部更新、压缩、融合不自动满足该前提。尚缺 δ、约化、符号算法、换帧和退出全程的指令上界。

## 两份研究资料如何影响 E3

[OpenAI 第 109 组](https://github.com/openai/math/blob/main/lean/docs/109.md)的[机器条件](https://github.com/openai/math/blob/main/lean/OAI/Computability/MultitapeWeakETH/Machine.lean#L117-L128)涉及均匀 m 位乘法输入对、密度 2^(−m/100) 和 Weak ETH。这里没有引入该假设。`Density.difference`、`recover` 给四点平方差恢复乘积的算术式，m=⌊(b−2)/2⌋ 保证 2xy<n。对同一个 b≥131072 位合数，若满足 Remaining、余量 c≤b、每叶收集的不同平方输入不超过实付步数，则全部到达字只能给出至多 2^(w+1+2·size b) 个输入。即使允许 2^⌊m/8⌋ 个平移起点，仅要求 t+x 与 t+y 出现在集合内，`Density.job` 证明可覆盖的输入对比例仍严格低于门槛。独立全域平方机及其他归约需另行分析。

受 [Bach 的小见证研究](https://doi.org/10.1090/S0025-5718-1990-1023756-8)启发，`small_base`、`split_failure` 对每个 DeepHalf.Trap 无条件证明 2 至 1024 每个底数均互素，费马总幂失败，沿二幂分解的每个位置均避开 ±1。`simultaneous` 将此与上面的实际选中字合在同一合数。`total_bill` 仅对 n−1 的普通二进制总幂、每个平方实付 LucasPair.price 的 K=16384 排程给出至少 47b²。找到小底数不消除长幂开销。无中间检查的 LucasBridge 分段有自己的费用公式，本下界没有套用到那里。

## 云端复验

根目录 `${WORKDIR}`。沿用 [上一轮](E3-deep-half.md) 的 view12 复制为 view13，附加 E0a `R0072` 中 RaceStripDecision 至 RaceStripBill 与 RaceDuoDensity 至 RaceDuoCounts 共 15 个依赖，来源包 e3-duo.tar 的 SHA256 为 `原校验值已省略`。各依赖分别严格编译、重放。按原 LEAN_PATH 保留 phase9 的 Lucas 库及 race-batch、crt、lift、band、prefix、mixed 依赖，运行

```sh
E3_LOG_DIR=logs/phase13 bash tools/e3/duo-stop.sh view13/.lake/build/lib/lean pair11/lib
```

Lean 4.36.0 三项严格选项，重新编译和重放 20 个模块，80 项公理审计仅允许 propext、Classical.choice、Quot.sound。记录在 `logs/phase13/duo.1DrX42bV`。

运行文件对应本地提交 `R0157`，与云端逐字节一致。e3-final13.tar 的 SHA256 为 `原校验值已省略`。检查点 `checkpoints/phase13/verified` 的 SHA256 为 `原校验值已省略`。
