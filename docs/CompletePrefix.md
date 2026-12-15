# 主判定只需处理实际到达的输入

[冻结题面入口](../BitRace/CompletePrefix.lean) · [分流表](../BitRace/Replay/Dispatch.lean) · [后继状态](../BitRace/Replay/Continuation.lean) · [成本和概率](../BitRace/Replay/ContinuationCost.lean) · [交错帧](FrameGuard.md)

[精确核验和重试判据](ExactRace.md)保留本页的简明接口，并允许按输入位长分别用足真实余量。

## 可直接使用的定量目标

令 $b$ 是输入位长。取固定块宽 $K=16384$、起点 $M\ge131072$。只要构造一张**固定的有限控制表**，在下述实际到达的状态上有正确轨迹，且满足可靠性、覆盖性和 $23T\le15b^2$，即可由 `Dispatch.Job.block_16384` 得到完整冻结命题。$T$ 是后继程序停机前的步数。

这是一条充分条件。尚未构造这样的后继。该程序可以采用其他素性判据，无需返回底数的阶，但必须满足下列约束。

| 项目 | 要求 |
| --- | --- |
| 到达范围 | $b\ge M$、$n$ 是奇数、抽样字长正确，且已通过低阶前筛 |
| 真实轨迹 | 从恢复的交错帧开始执行，整数带、另一个栈为空。后继程序没有额外的随机带或证书输入。 |
| 可靠性 | 任何实际到达并接受的输入都必须是素数。 |
| 覆盖性 | 素数上，所有缩放后底数的阶超过 $2^{\lceil b/2\rceil+\lfloor b/256\rfloor}$ 的字都要被接受。这些字已证明一定能到达。 |
| 时间 | 每一条实际到达的路径都要限时，包括素数上的失败尝试及非素数上的迟拒绝。 |

坏字也可以通过其他可靠条件接受。不同输入、不同路径的步数可以不同，控制表必须固定。已证明的入栈规律、短字概率和重试费用在这条接口内统一使用。

## 有限分流消掉哪些任务

扫描后 A 栈为高位在先的整数，B 栈为高位在先的标记底数。分流器把 A 栈逐位移到 B 栈，带控制标记隔开两段数据。未达起点时状态只记有限长整数，达到后只需记最后读到的一位。

- 小于 $M$ 位时查有限状态表，正确处理 0、1、2 和其他小数。大偶数直接拒绝。这两种路径分别在同样的 $3b+2$ 步后进入停机状态。
- 大奇数按标记恢复原始两栈，分流和还原共 $6b+3$ 步。继而[装帧](FrameGuard.md)并执行[低阶前筛](GuardMachine.md)。
- 相等出口直接拒绝。另一出口把模数和两份原始底数交给后继程序，工作轨清零。入口为 `stack (Frame.ready e d N n x) []`，其中 $N=\lceil(b+2)/K\rceil$。

查表只针对预先固定的有界集合。表的状态数可以大得不适合实际部署，分流器并没有把无界素性判断算作一条指令。

## 可以调节的预算

[`Frame.share`](../BitRace/Replay/FrameBill.lean) 证明，对每个固定 $Q\ge2$，选 $K\ge\max(16384,236Q)$，从 $b\ge 8K$ 起，扫描、抽样、分流、装帧、前筛、复位及固定收尾合计满足 $QH\le b^2$。这里把制证端写字也计入 $H$。$K$ 只选一次，不能随单个输入增长。

- 直接比较时，素数和非素数后继分别可用常数 $a,c$，例如素数端只需 $QT+b^2\le Q(V(b)+a)$，此时要求 $M\ge8K+2a$。重试已由 E2 和覆盖性解决，固定误差由现有等价定理消掉。
- 无固定误差的简明条件是 $T\le(2/3-1/Q)b^2$。取 $Q=69$ 和 $K=16384$，得到 $T\le15b^2/23$。该条件只约束到达路径。

以 $b=131072$ 为例，已计前端 166,318,246 步。使用上面的统一充分条件，后继至多可用 11,204,262,511 步。保守合计比 $V(b)=11,453,802,336$ 少 83,221,579 步。这些是根据已验证公式计算的预算，尚无满足预算的完整判定程序。

## 复核

```lean
import BitRace.CompletePrefix
open BitRace.Dispatch
#check BitRace.Frame.uniform_share
#check high_reaches
#check Job.charge
#check Job.generator
#check Job.frozen
#check Job.of_margin
#check Job.block_16384
```

```sh
lake build BitRace.CompletePrefix
python3 tools/complete_prefix.py
python3 -B -m unittest -v tools.test_complete_prefix
bash tools/bit-race-d3/check.sh
```
