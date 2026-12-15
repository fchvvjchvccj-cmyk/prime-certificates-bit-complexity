# 后继的精确时限与重试判据

[冻结原题接口](../BitRace/ExactRace.lean) · [两条双向等价](../BitRace/Replay/ExactWindow.lean) · [固定费用](../BitRace/Replay/FixedFloor.lean) · [后继输入](CompletePrefix.md)

## 当前可以使用的两个入口

在已实现的分流、装帧与前筛之后，只对实际到达的状态计后继步数。令 $b$ 为位长，$d=1+\lfloor3b/8\rfloor$ 为随机位数。$H$ 是固定前端按制证端计算的费用，已含写字和固定收尾，随着 $K,b$ 确定。$T_z$ 是后继在该字上的步数，未到达时取零。

- **覆盖全部大阶字时**，用 `Job.from_exact_time`。给出接受可靠性、覆盖性及精确的素数和非素数时限，F 被推出。
- **采用其他成功集合时**，用 `Job.from_exact_retry`。不要求大阶覆盖。改为提供全部字上的加权费用不等式，既允许部分大阶字被拒绝，也允许有其他可靠的成功条件。

两条路线都需要同一个固定有限控制后继的真实执行轨迹。它们都还没有提供这样一个胜出的后继。

## 核验端的精确上限

对于 $K\ge16384$、$M\ge8K$ 且 $b\ge M$，下式在每条到达路径上成立，等价于整棵重放树满足含固定误差 $c$ 的核验时限。

$$
H+T_z+1\le V(b)+c+d .
$$

这里的 1 来自核验端的尾检。前端费用采用制证端的定义，因此应扣回 $d$ 个写出位。对所有完整字，尾部再加一位会产生同价拒绝，不能把接受路径排除在时限之外。对于未到达路径，已经证明无须另给上界。

例如 $b=131072$、$K=16384$、$c=0$。

| 项目 | 步数或位数 |
| --- | ---: |
| $H$ | 166,318,246 |
| $d$ | 49,153 |
| $V(b)$ | 11,453,802,336 |
| 前一版 $\lfloor15b^2/23\rfloor$ 充分上限 | 11,204,262,511 |
| 新的 $V(b)+d-1-H$ 上限 | 11,287,533,242 |
| 新增可用步数 | **83,270,731** |

这张表使用[固定误差消除定理](FixedSlack.md)允许的非严格中间时限。完整冻结结论仍要求严格小于，最后通过有限控制重编译恢复。数值变化来自改进证明中的预算分配，不能据此声称算法本身加速了。

## 制证端按所有失败尝试计费

记 $U=U(b)$，$f$ 为抽样失败概率。每次尝试按 $2^{-d}$ 的权重取字。`Job.exact_retry` 在每个大素数上证明如下等价式。

$$
F(p)\quad\Longleftrightarrow\quad H+\mathbb E[T_z]+Uf<U .
$$

其中失败叶的时间已在期望中计算。若没有成功字，$f=1$，右式不成立。若想直接用整数日志复核，设 $L=2^d$、$B$ 为失败字数，只须比较

$$
LH+\sum_z T_z + UB < LU.
$$

如果每次都用尽前述核验上限，且 $c=0$，示例中的单次余量为 212,960 步。由此得到足够的失败率条件 $f<6655/357939514$。对更早拒绝的候选，应代入实际费用，不能把这个足够条件当成失败率的必要限制。

## 复验

```lean
import BitRace.ExactRace
open BitRace.Dispatch.Job
#check verifier_clock
#check exact_deadline
#check exact_retry
#check from_remaining
#check from_exact_time
#check from_exact_retry
```

```sh
lake build BitRace.ExactRace
python3 tools/exact_race.py
python3 -B -m unittest -v tools.test_exact_race
bash tools/bit-race-d3/check.sh
```

[整数和有理数核对程序](../tools/exact_race.py)附带严格边界、零成功字及 16,384 组小树对照。
