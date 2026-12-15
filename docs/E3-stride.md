# E3 · 任意块长的二进制等距筛

主入口 [StrideFrozen](../tools/e3/StrideFrozen.lean)，命名空间 `BitRace.Replay.Composite.Stride`。沿用 [上一轮](E3-early.md) 的几何和判据，去掉块长上限。对所有奇数 n>1，这张有限控制表精确识别

    n = 1 + 2^h + … + 2^((r−1)h)，2 ≤ h < r。

命中时直接拒绝整数，无需素因子表、模幂或抽样。未命中时保留后继义务。该判据仅覆盖一类合数。

## 算法与证明

[StrideNumber](../tools/e3/StrideNumber.lean)、[StrideExact](../tools/e3/StrideExact.lean) 以最低位 1 为起点，把二进制表示解析为相邻两个 1 之间的零数列表 g。若列表非空且全部等于同一个正数 a，且列表长度大于 a，则 h=a+1，r=列表长度+1。这正是 `detects`。由 `Early.composite` 得到合数，见 `safe`。例如素数 73 的块长与项数都为 3，严格比较会放行。全 1 也放行。

具体扫描保留每个原始位并附一个活动位，初始活动位都为真。用固定进制 256，两个计数器分别处理本段内活动零的数量和全串活动分隔符 1 的数量。

1. 每组 256 个活动项只保留最后一个活动标记。段内计数在每个分隔符清零，分隔符计数贯穿整趟。原始位不变。
2. 第一段给出本轮参考余数。若任何一段余数不同，完成本轮后立即放行。若余数一致且有段内计数进位，进入下一轮。
3. 高位优先于此前比较结果。每轮比较分隔符总数和段长的本位，仅在相等时沿用低位的比较结果。没有段内进位时，分隔符计数若仍有进位则必大于参考值。最后要求段长非零，避免误拒全 1。上一轮既有进位且余数相同，最终全相等的正间距不会被这个保护条件漏掉。

[StrideCell](../tools/e3/StrideCell.lean) 的 `tick_eq` 和 `reduce_info` 给出进位、整除和等长性质。[StrideWalk.travel](../tools/e3/StrideWalk.lean) 验证一次双栈往返。[StrideTest.verdict](../tools/e3/StrideTest.lean) 证明早退和余数递推。[StridePlan.path_exists](../tools/e3/StridePlan.lean) 证明实走轮数 j 的上界。这里的轮数只用作证明参数，机器不会事先获取 j 或 b。

## 实付费用与恢复

记 b=n.size，s=b.size，1≤j≤⌈s/8⌉。按 [StrideRuns.drive](../tools/e3/StrideRuns.lean) 的真实 Runs 累计冻结指令。该循环无需控制带。所有控制状态有限，含标记、计数器和两个方向的列缓冲。对接 [StridePort](../tools/e3/StridePort.lean)、[StrideReturn](../tools/e3/StrideReturn.lean) 时，末次扫描后在原数复位过程中同时清除工作位，不调用另有一次清扫的 `clean_run`。

| 实际操作 | 指令数 |
|---|---:|
| OddPlan 读取奇偶位 | 1 |
| 重建最低位、读余下整数位并压栈、读带尾 | 2b |
| 从逆序整数展开，跳过最低位 1 | 4(b−1)+3 |
| 每轮 b−1 个两位列，各有列标记 | 12(b−1)+4 |
| 恢复原数、清除工作位 | 4(b−1)+2 |
| 命中后的拒绝停机和验证尾部 | 2 |

单独从 A 栈顶为高位的 `n.bits.reverse` 开始，用 [measured](../tools/e3/StrideClock.lean) 恢复 A 和另一栈原内容，消耗

    bill(b,j) = 8(b−1)+5+j(12(b−1)+4)。

任意后继树可接两个出口，整数带和证书均保持原位。[StrideInput](../tools/e3/StrideInput.lean) 和 [StrideGuard](../tools/e3/StrideGuard.lean) 从原始整数带和空栈开始。设 label=2b+bill。若达到 131072 位并命中，对每个验证串 c，包括多余位和空串，验证总费用为

    v(n,c) = label+3 = (10+12j)b−8j ≤ b²/2048 < CM.V b。

`install` 给出真实 OddPlan，复用偶数快路，1 单独拒绝。`frozen_hit` 给出编译器 `run` 在精确费用下返回拒绝、少一步时返回 none。地址编码须把起点映到地址零。完整时限对所有命中字成立，不需要假设后继在该族上的运行速度。

未命中时从 A=`n.bits.reverse`、B 为空、整数带耗尽处进入 `Tail`。若后继树时间为 t，则验证共收 label+t+2。保留原证书逐字输出，后继时间仍须逐条证明。`transfer` 把后继的素数覆盖以及漏筛奇数上的可靠性转为整个方案的 Valid。`prime_credit` 证明大奇素数每次尝试的信用减少 label+1。若原方案本已付一次读入，替换时先扣掉原读入费用。不能默认新增前缀免费，也不能把此处费用直接套入恢复后的五轨帧。

给 E0a 的接口是抽样前的 `measured` 或从空栈开始的 `install`。原数及低位改写规则均可保留。实际 ShortTape/Focus 计划还有位长计数和辅助栈布局，须在相同入口接续后重新核算。给 E0c 的接口是 `wrapped` 和 `drive`。在命中侧没有执行投影或 Lucas 连续平方，不计这些阶段的费用。

## 旧筛漏过的同一合数

`beyond`、`joint` 证明对任意固定块长上限 B、正轮模数 W、位长下限和旧 Octant 选类函数，均有任意大的奇合数与 W 互素，底数 2 强测试在奇部已得正一，旧表 2 至 B 全部落空，旧标记缩放前筛也有选中单位字到达。新筛对同一个 n 的所有验证串都满足上面的拒绝界。这里的 z 见证旧方案可达性，新方案在实际抽样前已停机。

[独立回归](../tools/e3/stride_checks.py) 对照 32767 个小奇数、1000 个随机间隔串、逐字节分歧和相等边界。大样例中的步数由已证公式代入，未在 Python 中枚举冻结控制表。

| h | r | b | j | 结论 | 含验证尾部的指令数 |
|---:|---:|---:|---:|---|---:|
| 3 | 43717 | 131149 | 1 | 拒绝 | 2885270 |
| 5 | 26641 | 133201 | 1 | 拒绝 | 2930414 |
| 362 | 364 | 131407 | 2 | 拒绝 | 4467822 |
| 367 | 733 | 268645 | 2 | 拒绝 | 9133914 |
| 131071 | 2 | 131072 | 3 | 放行，假设后继立即停机 | 6029288 |

第四例直接核对了因子 2^733−1、hr 整除 n−1 的奇部、周期 2^(hr)≡1、旧 360 路落空以及原字长的八类缩放字。它由有限计算核对，未套用无界族构造中 r>2^h 的充分条件。第五例为 2^131071+1，含因子 3，若已安排试除 3 的早退，不会实走三轮。表中最后一项只展示等距筛自身最慢轮数，实际后继执行时间须替换假设的一步。

## 欧拉函数差值方案的压力测试

另一个独立结论见 [StrideGap](../tools/e3/StrideGap.lean)。据协作方给出的 GapRace 参数，取 k=⌊√⌊b/(size(b)+5)⌋⌋−1，T=2^⌊(b−1)/k⌋。`limits` 在 b≥131072 时证明 k≥74 且 b⁶<T≤2^⌊b/74⌋。`pressure` 用 [Interval.family](E3-interval.md) 的无条件 2^⌊b/53⌋ 界得到同一个合数上 1…T 全为单位，但任何含剩余类 2 的单位子群都不可能有阶整除 n−1。原因是 2 已为费马见证。未使用外部猜想。此族与上述强伪素数族分开，尚未证明有合数同时满足两组条件。

## 复验

工作目录 `${WORKDIR}`，Lean 4.36.0。lib/tools/e3 链接上一轮 `work18/logs/phase18/early.build/lib/tools/e3` 已核验模块。每轮严格编译及重放使用独立新目录。

```sh
set -eo pipefail
p=${WORKDIR}/rootfs/opt; export PATH=$p/lean/bin:$PATH LEAN_PATH=$p/mathlib/lib LEAN_NUM_THREADS=4;
E3_LOG_DIR=logs/phase19 bash tools/e3/stride.sh lib ../pair11/lib | tee logs/phase19/summary
python3 -IB tools/e3/stride_checks.py 2>&1 | tee logs/phase19/regression
```

14 个新增模块在云端通过严格编译及 leanchecker 重放，64 项公理检查通过。日志目录 `logs/phase19/stride.opq9hcqJ`，回归日志 `logs/phase19/regression`。

本地提交 `R0032` 的 14 个 Lean 文件及两份脚本与云端运行副本逐字节一致。归档 `../e3-final19.tar` 的 SHA256 为 `原校验值已省略`，检查点 `checkpoints/phase19/verified` 的 SHA256 为 `原校验值已省略`。

```sh
sha256sum --quiet -c checkpoints/phase19/verified
sha256sum --quiet -c logs/phase19/stride.opq9hcqJ/SHA256SUMS
```
