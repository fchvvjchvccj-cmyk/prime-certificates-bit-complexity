# 固定五次模乘、出口比较和复位

[定理入口与精确轨迹](../BitRace/GuardMachine.lean) · [固定控制表](../BitRace/Replay/GuardWiring.lean) · [模乘链](../BitRace/Replay/Unrolled.lean) · [恢复扫描](../BitRace/Replay/RestoreCheck.lean) · [总费用](../BitRace/Replay/GuardShare.lean) · [短字成功率](MarkedOrder.md)

[新装帧定理](FrameGuard.md)已经从普通短字栈接到该段。下文单独列出前筛本身的计时，方便调用者在其他布局中复用。

## 可以直接接入的部分

对奇数 $n$、原始字 $0<x<n$，取 $b=\mathrm{size}(n)$、固定块宽 $K\ge16384$、$b\ge8K$、$N=\lceil(b+2)/K\rceil$、$R=2^{KN}$。把 $x$ 解释为蒙哥马利域的 $g=x/R\bmod n$。已构造一张有限控制表，入口和两个出口对应真实 `Runs` 轨迹。

1. 从预排好的 A 栈 `sheet e d N 0 y n x 0 x` 开始，B 栈可有任意底部数据。$y$ 是任意旧值。
2. 以固定次序执行平方、乘底数、平方、平方、乘底数。指数依次为 $2,3,6,12,13$。操作次序写在控制表里，不读取额外操作带或新随机位。
3. 比较每一列的结果轨和底数轨，同时将工作轨清零，恢复 A 栈为 `sheet e d N 0 0 n x 0 x`。B 栈底部、A 栈底部和未读整数带保持原样。
4. 若相等，进入 `go true`，调用者可直接拒绝。若不同，进入 `go false` 继续剩余判定。两个出口都不额外执行跳转或停机。

**尚缺**前筛后真正完成素性认证的程序。该段自身没有接受输入的权限，只有拒绝和继续两种用途。

## 为什么只比较一次

最后一步的右乘数就是 $x$。协作者的 [`running_lt`](../BitRace/EF/Criterion/Radix.lean) 证明每一轮的中间值都小于右乘数加模数。因此实际输出 $t$ 满足 $t<x+n$。又有 $t\equiv g^{12}x\pmod n$，所以

$$
t=x\quad\Longleftrightarrow\quad g^{12}x\equiv x\pmod n.
$$

于是前一版接口允许的第二个代表 $x+n$ 在这里不会出现。比较无需进行加法，也不用携带进位。一次往返只需在有限控制中记住至今是否每位都相等，复位和比较合并进行。

任意输入上，若 $g$ 的阶整除 12，必定走相等出口。素数时 $x$ 可逆，反向也成立。由[统一非零缩放计数](../BitRace/Replay/HighOrder.lean)，这一步不损失原有的大阶短字成功率保证。合数上的其他低阶或高阶路径仍需单独分析。

## 完整段落计时

每次往返费用 $C=(20K+8)N+4$。每次模乘先用一次往返整理，再用 $N$ 次往返完成模乘和约化。末次比较复位用一次往返，合计

$$
T=(5N+6)C,\qquad 64T\le b^2 .
$$

| 已计费用 | $b=131072$，$K=16384$，$N=9$ 时的步数 |
| --- | ---: |
| 单次往返 | 2,949,196 |
| 五次模乘及整理 | 147,459,800 |
| 比较、复位并到达出口 | 2,949,196 |
| 整段 | 150,408,996 |
| $b^2/64$ | 268,435,456 |

这段实现取消了旧版的 11 步操作带读取，增加一次恢复扫描。新旧费用对应不同终点，不能相加。此处也没有将这一小段的界推广到整条长度随输入增长的幂链。

## 复核

```lean
import BitRace.GuardMachine
open BitRace.Marked.MontGuard
#check chain
#check restored
#check compare_run
#check single_match
#check exit_iff
#check complete_pass
#check circuit_share
```

```sh
lake build BitRace.GuardMachine
python3 tools/marked_order.py
python3 -B -m unittest -v tools.test_marked_order
bash tools/bit-race-d3/check.sh
```
