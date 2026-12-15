# 从两个普通栈到低阶前筛出口

[完整轨迹](../BitRace/FrameGuard.lean) · [装帧程序](../BitRace/Replay/FrameTable.lean) · [总步数](../BitRace/Replay/FrameBill.lean) · [固定前筛](GuardMachine.md) · [短字概率](MarkedOrder.md)

[完整分流归约](CompletePrefix.md)已处理小输入和偶数，并将下面的前筛和费用接入统一候选。这里单独给出装帧轨迹。

## 装帧入口

`BitRace.Frame.through` 从 A 栈的 `n.bits.reverse` 和 B 栈的 `x.bits.reverse` 开始，其中 $n$ 为奇数，$0<x<n$。这正是[固定标记扫描器](../BitRace/Replay/MarkedLoader.lean)提供的两个普通二进制栈。结论包含真实的双栈 `Runs`，从该状态执行到相等或不相等的后继入口，并证明扫描、抽样、装帧、五次模乘、比较复位和分流的合计费用上界。

设 $b=\mathrm{size}(n)$，$K\ge16384$ 为固定块宽，$b\ge8K$。用 $d=1+\lfloor3b/8\rfloor$ 个随机位，取固定高位和三个固定低位的底数 $x$。此时 $j=\mathrm{size}(x)=d+4$。**从原始输入到前筛出口，连同制证端写字的已知费用在 $b^2/64$ 内。** 对完整随机字，核验端的对应前缀不更贵。

该结论并没有断言前筛通过就能接受。实际后继仍须从输出帧完成素性认证。后继费用还要在同一台候选机上证明。这里也没有将一个精确时间上界当作一次实际的超大状态表运行。

## 三段装帧

1. [保存整数和补位](../BitRace/Replay/FrameBlocks.lean)。把高位在先的整数逐位压到 B 栈，每位加一个控制标记，初始就放好一个补零及结束标记。回读时最低位在先。每满 $K$ 位写一列，结束时再写最后一列，即使最后的缓冲区为空也照写。列数恰好是 $N=\lfloor(b+1)/K\rfloor+1=\lceil(b+2)/K\rceil$。下面原有的底数位不会被误读。
2. [装进底数的两个副本](../BitRace/Replay/FrameWord.lean)。B 栈的底数按高位在先分块。每读 $r$ 位、数值为 $c$ 的一块，在列中同时更新两份累积量 $v\gets 2^rv+c$。每块用一次完整往返。[进位证明](../BitRace/Replay/FrameShift.lean)保证进位在固定控制范围内。正好整除时，末次空块负责识别结束。
3. [转换方向](../BitRace/Replay/FrameTurn.lean)。用半趟扫描反转列和列内位序，并在控制表中统一交换两个栈的名字。后续控制表可直接按通常布局运行，第二个栈逻辑为空。无需第三个栈或额外输入带。

分流出口处的交错帧恢复为 `sheet e d N 0 0 n x 0 x`。这让下一段计算可以复用模数和原始字。后续若需不同排列或转回普通编码，仍要支付转换费用。

## 费用拆解

记每列宽度 $m=5K+1$，一次往返的费用 $C=4(m+1)N+4$。

| 阶段 | 指令数 | $b=131072$、$K=16384$ |
| --- | --- | ---: |
| 读入和抽样，按制证端计 | $2b+3d+6$ | 409,609 |
| 整数装列 | $5b+8+N(m+1)$ | 1,392,666 |
| 底数分块与移位 | $j+1+(\lfloor j/K\rfloor+1)C$ | 11,845,942 |
| 半趟转向 | $2(m+1)N+2$ | 1,474,598 |
| 固定五次模乘、比较和复位 | $(5N+6)C$ | 150,408,996 |
| **合计** | **不超过 $b^2/64$** | **165,531,811** |
| $b^2/64$ | | 268,435,456 |

[全称时间定理](../BitRace/Replay/FrameBill.lean)还允许任意 $j\le b$。上表使用制证端较大的固定费用。一次往返中的控制表是有限的，规模可以非常大。示例数字按已证明的公式计算。

## 复核

```lean
import BitRace.FrameGuard
open BitRace.Frame
#check pack_modulus
#check load_word
#check turn
#check load
#check finite
#check all_bound
#check through
#check rejects_exactly
#check Backend.raw_F
```

```sh
lake build BitRace.FrameGuard
python3 tools/frame_guard.py
python3 -B -m unittest -v tools.test_frame_guard
bash tools/bit-race-d3/check.sh
bash tools/e3/gap.sh --joint
```

[数值核对器](../tools/frame_guard.py)用一个具体的列编码逐位模拟读、写、补位、分块、进位与翻转。Lean 证明允许任意满足类型要求的列编码双射。小规模回归检查两份底数、模数、空工作轨和精确步数。
