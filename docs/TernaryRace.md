# 精确拒绝三项等间距中的非三幂间隔

[冻结机器入口](../BitRace/TernaryRace.lean) · [独立模拟](../tools/ternary_race.py) · [对抗测试](../tools/test_ternary_race.py) · [协作方此前的漏筛族](E3-shape.md)

**新结论**　对于二进制恰有三个 1 的奇数，只有在间距确实相同，且共同间距 $h$ 不是 3 的幂时，此筛才拒绝。两类已知的无界漏筛例都被捕捉，包含任何固定间距整除补筛仍会漏掉的那一族。其他奇数交给原后继。不会根据漏筛推断素性。

## 复用和修改

沿用协作汇总 `R0010` 中 `tools/e3` 下的 `BlockShape`、`ShapePrime` 素数必要条件，以及 `StrideCell`、`StrideWalk`、`StridePlan`、`StrideRuns`、`StrideNumber`、`StrideExact`、`StridePort`、`StrideReturn`、`StrideClock`、`StrideInput`、`StrideGuard`、`StrideFrozen` 的扫描和接线方法。在独立的 `Replay.Composite.Ternary` 命名空间重验。原基数为 256，本版取 $729=3^6$，改掉投票条件，另设只对恰好三项才工作的入口。无需导入整套长模幂工程。

对

$$
  n=1+2^h+2^{2h}
$$

若 $n$ 是素数，则 $h=3^a$。扫描的是两个 1 之间的零个数 $g=h-1$。当 $g\ge729$ 时，

$$
 g+1\text{ 是 3 的幂}
 \quad\Longleftrightarrow\quad
 g\bmod729=728\ \text{且}\ \lfloor g/729\rfloor+1\text{ 是 3 的幂}.
$$

最后一位只需与 $3^a-1$ 比较，$0\le a\le6$。两个间隔的本位余数一旦不同，立即交给后继。发现非三幂的低位只能记录，必须在两个间距的所有高位也相同后才拒绝。

[列和必要条件](../BitRace/Replay/TriStart.lean) · [原数唯一分段](../BitRace/Replay/TriNumber.lean) · [逐轮运行](../BitRace/Replay/TriRun.lean) · [选择性读入和复原](../BitRace/Replay/TriFastAll.lean)

## 两族与一个边界

- 第一族取 $h=19\cdot3^{k+2}$，固定因子 19 使它永远不是三幂。
- 第二族取 $u=3^k,\ X=2^u,\ C=X^2-X+1,\ h=uC$。$k>0$ 时，$C>3$，且 $3\mid C,\ 9\nmid C$。若 $h$ 是三幂则 $9\mid C$，矛盾。故整个无界族都被新筛拒绝。这里没有预置随 $k$ 变化的素因子。[构造和边界证明](../BitRace/Replay/TriPast.lean)由协作方 `ShapeTriple`、`BeyondSeed` 的参数化改造而来。
- 第二族在 $k=0$ 时给出 $h=3,n=73$，是素数，必须放行。$h=1$ 也必须放行。另取两个不等间距 732 和 1461，它们低位相同且低位已表明不是三幂，若未检查高位就会误拒。

## 真实费用及适用范围

读入时只需把最低位之后的 1 的个数饱和到 3。若计数不等于 2，重扫次数 $j=0$，只付 $2b$ 的读入费及一条奇偶分流指令，输入原样交接。否则 $1\le j\le\lceil\mathrm{size}(b)/9\rceil$。每一轮的有效计数整除 729，原始位保留到复原结束。令

$$
 L(b,j)=2b+
 \begin{cases}
 0& j=0,\\
 8(b-1)+5+j(12(b-1)+4)&j>0.
 \end{cases}
$$

- 命中时，`frozen_hit` 给出对任意核验串的真实首次停机。$L+3$ 步返回拒绝和空输出，少一步返回 `none`。当 $b\ge131072$ 时 $2048(L+3)\le b^2$，且 $L+3<V(b)$。
- 漏过时，原后继的选择串和答案不变，树时间增加 $L+1$，素数的加权收益精确减少 $L+1$。整条漏筛路径仍需另证时限。

| 测试 | 位长 | 重扫 | 核验拒绝步数 |
| --- | ---: | ---: | ---: |
| $h=65536$ | 131073 | 2 | 4,456,466 |
| 第一族 $k=6$ | 249319 | 2 | 8,476,830 |
| 第二族 $k=2$ | 4709395 | 3 | 216,632,146 |

第一族 $k=6$ 的间距是 124659。注意 $2h+1$ 必为奇数，因此 131072 位时的 4,456,432 只是按两轮代入的上界，不能作为实际命中样例。

```sh
python -m tools.ternary_race
python -m unittest tools.test_ternary_race
```
