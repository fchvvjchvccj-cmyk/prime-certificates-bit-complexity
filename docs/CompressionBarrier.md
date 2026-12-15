# 将前端实际费用计入压缩下界

[逐路径界](../BitRace/CompressionBarrier.lean) · [固定费用](../BitRace/Replay/FixedFloor.lean) · [期望余量](../BitRace/Replay/MeanPrice.lean) · [概率与总节省](../BitRace/Replay/StrictMass.lean) · [任意阈值](../BitRace/Replay/PriceThreshold.lean) · [前一版请求下界](RequestBarrier.md)

## 攻关时可以先排除什么

固定当前扫描、装帧和前筛程序，设 $b$ 为输入位长，块宽 $K\ge16384$，$b\ge M\ge8K$。对当前大阶覆盖路线，严格 F 要求在每个这样的素数上都有相当一部分字低于下表中的后继时间。比例以**所有等长随机字**为分母，包括失败字。令 $\alpha=215/(2K)$。

| 后继程序停机前用时 $T$ | 实际到达、阶足够大、接受且满足该时间的字，其概率严格大于 | $K=16384,b=131072$ |
| --- | --- | ---: |
| $T<b(b-2)$ | $1/3+\alpha+35/(2b)$ | 34.0028127% |
| $3T<2b(b-2)$ | $3\alpha/2+55/(2b)$ | 1.00517273% |

上表列出必要条件。实际候选能否达到这些比例仍待证明。数值列为舍入显示，精确下界分别为 $267409/786432$ 和 $2635/262144$。

对 E2、E3，约束更强。若在相应的输入上核验时限最多有固定误差 $c\le b$，则**每一条实际到达的路径**都满足第二行的严格时间界，包括被拒绝的字。

对[整除复用程序](ReuseOrder.md)，成功必须产生一个指数 $d$ 满足 $d^2\ge n-1$。若各请求的指数都不超过 $2^m$，则 $2m\ge b-2$。第二行的路径必有 $3T<4mb$，故不可能实际支付每层平均至少 $4b/3$ 步的总搬运。若一次读和一次写分别支付相同位数，则只将两者各缩至 $2b/3$ 仍不够。

要应用这个排除结论，仍须证明具体链长、读写时序和费用确实存在，且没有重复收费。它不排除不构造这些指数、跨层合并、只接触少量位或完全不同的计算方法。

## 推导

**第一步。** 在大奇数上，所有叶的制证费用均为 $H+T_z$，其中 $H$ 只取决于 $K,b$，而 $T_z$ 在前筛直接拒绝时为 0。$H$ 包括分流、写字、装帧、五次模乘、比较和复位等已知开销。按每列宽度、列数和底数位长逐项下界化，得到

$$
H\ge 28b+\frac{215}{2K}b^2.
$$

**第二步。** 按每个字的权重求和，严格 F 给出

$$
\mathbb E[T_z]<U(b)-H\le(2/3-\alpha)b^2-20b.
$$

这里用到 $3U(b)\le2b^2+24b$。并未把失败尝试的开销清零。

**第三步。** 给定后继阈值 $t>0$，费用达到 $t$ 的字共占概率 $h$，则 $ht\le\mathbb E[T_z]$。再扣掉至多 $1/(2b)$ 的低阶字，可得到低于阈值的高阶成功字比例。代入 $t=b(b-2)$ 和 $t=2b(b-2)/3$ 就得到开头两行。

**第四步。** 记 $A$ 为全部高阶字。除了路径比例，还有一个允许正负抵销的节省要求。超预算路径会直接消耗其他路径节省的空间。

$$
\sum_{z\in A} 2^{-|z|}\bigl(b(b-2)-T_z\bigr)>
(1/3+\alpha)b^2+35b/2+1 .
$$

[独立计算器](../tools/traffic_budget.py)通过整数和有理数核对上述公式，不执行大参数的完整状态机。

## 复核

```lean
import BitRace.CompressionBarrier
open BitRace.Dispatch.Job
#check exact_cost
#check strict_escape
#check mean_bound
#check signed_saving
#check price_cap
#check compressed_escape
#check verifier_cut
#check compressed_words
```

```sh
lake build BitRace.CompressionBarrier
python3 tools/traffic_budget.py --bits 131072 --block 16384
python3 -B -m unittest -v tools.test_traffic_budget
bash tools/bit-race-d3/check.sh
```
