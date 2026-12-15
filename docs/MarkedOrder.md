# 固定标记短字和低阶前筛

[短字扫描器](../BitRace/Replay/MarkedLoader.lean) · [生成与核验接口](../BitRace/MarkedOrder.lean) · [蒙哥马利前筛](../BitRace/Replay/MontGuard.lean) · [原始字接线](../BitRace/RawOrder.lean) · [进度](worklog/2026-12-12-bit-race-f-progress.md)

[后续固定控制表](GuardMachine.md)已把出口比较和恢复帧接入，并省去操作带。本页保留原始连续幂接口和短字覆盖证明。

## 给 E0a、E2 和 E3 的结论

对 $b\ge131072$，用 $d=1+\lfloor3b/8\rfloor$ 个随机位组成 $w\in[0,2^d)$。栈上的整数改成

$$
x=8(2^d+w)+3 .
$$

**同一输入上固定任意非零模缩放 $s$，令 $a=sx\bmod p$。** 当 $p$ 为素数时，阶不超过 $2^{\lceil b/2\rceil+\lfloor b/256\rfloor}$ 的字仍然严格少于 $2^d/(2b)$ 个。$s$ 可由输入决定，不能逐字任意改变。余下的字全部通过[按需剥除](PrefixOrder.md)的合格路线。即便额外筛掉 $a^{12}\equiv1$ 的字，原有的 F 证明门槛也够用。

- **普通底数**取 $s=1$。$x\equiv3\pmod8$，所以不会选中二幂，也不会有 $x^3=n+1$ 或 $n=(x^2+1)(x^3+1)$。这些断言针对群友给出的特殊参数关系。没有声称已排除所有合数上的低阶元素。
- **原始蒙哥马利字**取 $s=R^{-1}$。同一栈字 $x$ 直接表示 $a=x/R\bmod n$，无需先把 $x$ 乘以 $R$ 转换格式。$a$ 可能是二幂，不能把关于 $x$ 的形状结论照搬给 $a$。阶整除 12 的情况可由算术前筛直接剔除。
- **非素数输入**可提前拒绝。筛选是必要条件，不能仅凭通过前筛接受输入。保留因子认证、主幂和最终互素性检查仍须可靠，所有拒绝路径仍须计时。

## 为什么缩放不损失概率

[同阶计数](../BitRace/Replay/OrderCount.lean)的每个阶组使用整数乘积 $m=x_1x_2$。现在映射到 $ms^2\bmod p$。因 $x_i<2^{d+4}$、$2^{2(d+4)}\le p$ 且 $s\ne0$，该映射对不同乘积仍为单射。若两个缩放后的底数都是 $r$ 次单位根，乘积也属于同一根集。每个乘积的有序分解数和可用的不同阶数不变。[缩放计数](../BitRace/Replay/HighOrder.lean)遂给出同一个失败率上界。这个证明无需筛掉全零或全一随机字。

## 栈布局与精确计时

`Core.plan` 先向 B 栈依次写入 1、1、0，再执行原输入扫描器，故固定多用三步。到达后端时 A 栈为 `n.bits.reverse`，B 栈为 `true :: (z.reverse ++ [false,true,true])`。两者均高位在先，且整数带已经读完。令 $W$ 为后端停机前的实际步数，完整字对应

$$
g=2b+3d+W+6,\qquad v=2b+2d+W+7 .
$$

[联合定理](../BitRace/MarkedOrder.lean)直接接到真实重放树和冻结原题。后端须给出执行轨迹、接受语义、所有小输入的正确性、素数 E2 和非素数 E3。满足这些条件才可用常数消除定理返回严格时限。

## 不做蒙哥马利转换的 12 阶筛

设 $K\ge16384$ 固定、$b\ge8K$，$N=\lceil(b+2)/K\rceil$、$R=2^{KN}\ge4n$，取奇数 $n$。已在预排的两条槽位中放入 $x$ 时，执行群友的连续模幂电路，将指数依次推进到 2、3、6、12、13。输出满足

$$
t\equiv a^{13}R\equiv a^{12}x\pmod n,\qquad 0\le t<2n .
$$

因此当 $a^{12}\equiv1$ 时必有 $t=x$ 或 $t=x+n$。素数输入上反向也成立，因为 $0<x<p$。在非单位输入上允许额外拒绝。原始字解释中的逆元只用于证明，实际电路不调用求逆算法。

[`MontGuard.run`](../BitRace/Replay/MontGuard.lean)证明已装好帧和操作带的五次模乘及调度费用为

$$
5\big((20K+8)N^2+(20K+12)N+6\big)+1\le b^2/64.
$$

在 $b=131072$、$K=16384$ 时，$N=9$，这段电路用 147,459,811 步，上界为 268,435,456 步。**该费用没有覆盖从短字栈到交错帧的装载、出口比较、后续判定和停机。** 固定 5 次模乘可以这样计费，线性次全宽模乘仍会遇到群友 [`ChainBudget`](../BitRace/EF/Criterion/ChainBudget.lean) 的超时下界。

## 复核

```sh
lake build BitRace.RawOrder
python3 tools/marked_order.py
python3 -B -m unittest -v tools.test_marked_order
bash tools/bit-race-d3/check.sh
```

[独立脚本](../tools/marked_order.py)为核对数学语义使用模逆，记录每步冗余代表。小输入对照还验证了该乘法的末次右操作数为 $x$ 时有 $t<x+n$。强于接口给出的 $t<2n$，已用于进一步简化出口。
