# 同一列放齐所有槽的位块

[组合程序和判据](../BitRace/BatchRace.lean) · [逐块复算](../tools/batch_race.py) · [回归](../tools/test_batch_race.py) · [前版比较器](WideSlotRace.md)

**已验证的区间**从按位块排列的两个系数向量、零累加器、模数和两个定位标志开始，经过循环卷积、重新排布、同步约化和最后一次判断，到指定的真假后继入口为止。每一次往返都在同一台双栈机上，计入整列位宽。后继的停机和输出另计。

举例来说，固定 19 个槽，每槽 12 个位块，取 $K=16384$，第一组系数用 8 轮读完。乘法 364,912,928 步，重排 45,614,116 步，约化 182,456,464 步，判断 45,614,116 步，总计 **638,597,624 步**。输入仍需由调用方装好。

## 如何调用

命名空间为 `BitRace.PowerClass.Parallel`。固定槽数 $h>0$、块宽 $K>0$ 和参照槽 $j\in\mathbb Z/h\mathbb Z$。取 $B=2^K,D=B^N,0<R<N,L=N-R$。第 $i$ 个卷积槽是

$$
t_i=\sum_{k\bmod h} f_k g_{i-k}.
$$

- `run` 需要 $n$ 为奇数，$f_i<B^R$，各 $t_i<D$，$n<D$，$t_j+n\le D$ 及 $|t_i-t_j|<B^L n$。差值界严格成立才能使用最后的两值判断。
- `projective` 提供一组更易检查的充分条件。若 $f_i\le 2\cdot 2^A$、$g_i\le 2\cdot 2^C$，令 $b=\mathrm{size}(n)$、$R=\lfloor b/K\rfloor$。需有 $A+C+\mathrm{size}(h)+3\le w$、$b<w\le KN$、$A+2\le KR$。最后一式限制第一个输入，交换两组系数时须重新检查。
- 初始栈 A 以 `rows e N f g (fun _ => 0) n 1 (2^(N-R))` 编码。`run` 不读取额外随机位。所有退出都交给 `go (agree n (cyc f g) (cyc f g j))`，输入尾、A 栈底和 B 栈保持原状。工作区已改写。`View` 保证投影到各槽时有约化值、参照值、模数和清零标志，未假定原系数仍在。
- `accepted` 将判断为真接到 [`Degree.Projective.conclude`](../BitRace/Replay/ProjCheck.lean)。需要素数 $h$、互素、非平凡系数环、两份有效偏移表示、次数和 $h-1$、两个首项均为单位，以及 $\gcd(\deg P,h-1)\mid\mathrm{ord}_h(n)$。结论 `Restricts n h` 约束 $n$ 的每个素因子在模 $h$ 下的轨道。单独一次判断不能推出 $n$ 为素数。

## 程序为什么能接上

| 组件 | 负责的事实 |
| --- | --- |
| [BulkFirst](../BitRace/Replay/BulkFirst.lean)、[BulkOut](../BitRace/Replay/BulkOut.lean)、[BulkPass](../BitRace/Replay/BulkPass.lean) | 一列存所有槽在同一高度的三个数字和一个标志，另有一份模数块与两个总标志。每槽进位严格小于 $hB$。所选数字读到之前，已左移的乘数低块全为零。 |
| [BulkBus](../BitRace/Replay/BulkBus.lean) | 读一块第一向量，移动第二向量，更新全部累加槽。$R$ 轮后完成积，第二个标志离开最高列。 |
| [BulkFan](../BitRace/Replay/BulkFan.lean)、[BulkFeed](../BitRace/Replay/BulkFeed.lean) | 付费重排一次，将每个槽改为自身结果、公共参照、模数和原选择标志。此时标志已在第 $R$ 列，距出口恰有 $L$ 轮。 |
| [BulkZip](../BitRace/Replay/BulkZip.lean)、[BulkState](../BitRace/Replay/BulkState.lean) | 证明正反两个方向读写时，宽列投影与既有三轨程序逐列相同。零号槽的终止位可统一控制各槽。 |
| [BulkCut](../BitRace/Replay/BulkCut.lean)、[BulkJudge](../BitRace/Replay/BulkJudge.lean) | 同步运行 $L$ 轮，再一次扫描检查各槽约化值等于 $t_j$ 或 $t_j+n$，包括最高进位。 |
| [BatchRace](../BitRace/BatchRace.lean) | `testAll`、`run`、`projective` 串联真实 `Runs`，两条出口的附加时钟相等。`finiteState` 证明在有限后继下状态类型仍然有限。 |

一列宽 $m=h(3K+1)+K+2$ 位。单次双向扫描 $C=4(m+1)N+4$ 步。乘法、重排、约化、判断合计

$$
(R+1+L+1)C=(N+2)C.
$$

这里的“同时”指有限控制读齐一个物理列后将该列一次写回。每一栈位都要读写。$h,K$ 在构造控制表时固定，状态数可能极大。$N,R$ 可随输入改变，由结束标志决定轮数。若需要任意增长的 $h$，还缺少一台固定机器及其分批搬运和跨批进位证明。

## 同一尺度下的复算

$b=131072,K=16384,R=8$。每行采用最小正轨道次数 $d$ 和互补次数 $h-1-d$ 的[独立缩放位宽](ProjectiveRace.md)。前版是连续槽乘积与 $h-1$ 次比较的组件相加，尚未包含中间换帧。本版统计一次完整的上表程序，含内部重排。

| $h,d$ | $w$ | $N$ | 单趟往返 $C$ | 本版 $(N+2)C$ | 前版组件和 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 13, 1 | 185693 | 12 | 31,458,052 | 440,412,728 | 5,018,427,660 |
| 17, 1 | 188424 | 12 | 40,895,428 | 572,535,992 | 8,491,452,956 |
| 17, 4 | 225856 | 14 | 47,711,332 | 763,381,312 | 11,585,795,828 |
| 19, 1 | 189335 | 12 | 45,614,116 | 638,597,624 | 10,567,718,052 |
| 19, 2 | 210752 | 13 | 49,415,292 | 741,229,380 | 12,417,088,296 |

`prices` 由 Lean 内核核对三条 $d=1$ 数值。其余行用通式和以下脚本复算。Python 用每槽的已验证算法做对照，由 Lean 投影定理和指令语义给出时钟。没有执行几亿次 Python 栈操作。

```sh
python3 -m tools.batch_race
python3 -m unittest tools.test_batch_race
```

**还须另行计费**　从原输入找到因子和缩放量，核对单位、次数和标志，装出首列布局，汇合不同模数的轨道限制，排除剩余因子并正确停机。恶意数据不能预设满足 `run` 的入口界。母题的严格时限仍待证明。
