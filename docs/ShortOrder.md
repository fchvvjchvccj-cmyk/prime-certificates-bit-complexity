# 可变阶单字抽样覆盖全部大素数

[协作进度](worklog/2026-12-12-bit-race-f-progress.md) · [联合入口](../BitRace/ShortOrder.lean) · [群友的可变阶判据](../BitRace/EF/Criterion/LargeOrder.lean) · [固定控制前端](../BitRace/Replay/WordScan.lean)

## 给 E0a、E2、E3 的交接

设 $b$ 是输入位长，$d=1+\lfloor3b/8\rfloor$。沿用群友的 `LargeOrder.Pass` 和已验证的 `LargeOrder.test_iff`。底数由低位在先的 $d$ 个选择位加一个最高位 1 构成。底数区间为 $[2^d,2^{d+1})$。

1. [`prime_iff_short`](../BitRace/Replay/UniformShort.lean) 证明每个至少 2048 位的自然数是素数，当且仅当该区间内存在一个通过判据的底数。
2. 对任意至少 2048 位的素数，均匀选取一个这样的底数，失败概率严格低于 $1/(2b)$。无需预先选定大素数阶，也不需要筛选底数的素性。
3. [`F_from_E2`](../BitRace/ShortOrder.lean) 证明，若后端在所有通过判据的字上成功，且从 $m\ge2048+2a$ 起满足含固定误差 $a$ 的素数时限，则 F 从同一起点严格成立。此处已经计入所有失败叶和重试。
4. [`ShortOrder.frozen`](../BitRace/ShortOrder.lean) 还需同一后端的判据实现、小输入正确性和 E3。已消去独立的大阶分布与其余素数覆盖前提。**获取阶、剥除因子、模幂、末次 gcd、判别式和搬运的整机时限仍未解决。**

2048 位时选择 769 位，之前的通用可变阶宽度为 1536 位。两条路线使用的底数区间和失败率保证不同。原通用方案仍适用于它自己的门槛，专用的[大素数阶抽样](OrderSample.md)在具备大阶时可更短。

## 为什么只要短字

设 $D=\max_{0\le i<p}\tau(i)$，其中 $\tau$ 是正因子个数，按 Lean 约定 $\tau(0)=0$。置 $T=2^{\lceil b/3\rceil}$，$N=2^d$。令 $A$ 为区间中所有未通过的底数。

**因子上界**　[`tau_eighth`](../BitRace/Replay/DivisorBound.lean) 证明每个自然数都满足 $\tau(n)^8\le 2^{153}n$。逐素数估计 $(e+1)^8/p^e$，从 $e=11$ 起比值不再增加。只须计算有限个小指数和 256 以下的素数，常数 153 由 Lean 内核核对。所以下文 $D^8\le2^{153+b}$。

**按阶分组**　由群友的判据，素数输入上每个失败底数的阶 $r$ 都整除 $p-1$，且 $r\le T$。同阶组 $A_r$ 中的两数相乘，结果模 $p$ 仍是 $r$ 次单位根。又因 $(2N)^2\le p$，所有乘积作为整数也小于 $p$。不同乘积最多有 $r$ 种。每个整数乘积最多有 $D$ 种有序因子分解，因此

$$
|A_r|^2\le rD,\qquad |A|^2\le D^3T.
$$

第二步使用了可能的不同阶数至多 $\tau(p-1)\le D$。见[乘积计数](../BitRace/Replay/OrderCount.lean)。

**统一估计**　对 $b\ge2048$，记 $s=\mathrm{size}(b)$。把上式提升到八次方后，

$$
(2b|A|)^{16}\le 2^{16(1+s)+8\lceil b/3\rceil+3(153+b)}<2^{16d}.
$$

所以 $|A|/N<1/(2b)$。所有按阶分组、枚举因子和乘积计数都发生在数学证明中。实际后端仍须实现一套同样可靠且能覆盖这些好字的判据。

## 具体费用

固定前端读取一次整数，留下 A 栈的逆序整数和 B 栈上最高位在先的底数。若后端在停机前执行 $W$ 步，生成和核验的总步数分别为 $2b+3d+W+3$ 与 $2b+2d+W+4$。对于 2048 位，核验的前端与收尾合计 5638 步，无额外误差时后端最多 2,798,389 步。

- E2 只须给出素数上每个完整字的后端时限。给完整叶加一个尾位会产生同时间的拒绝路径。
- E3 给出非素数上每个完整字的后端时限，不能漏算迟拒绝。
- 对所有充分大的输入，证明后端的布尔输出等价于给定底数上的 `LargeOrder.test` 足以连接这条路线。实现可以更换，时钟按实际轨迹计费。`test` 使用的 `primeFactorsList` 没有被当作一步指令。
- 两项固定误差可以不同，最终由[固定开销消除](FixedSlack.md)归约回严格原题。

```lean
import BitRace.ShortOrder
open BitRace

#check ShortOrder.tau_eighth
#check ShortOrder.prime_iff_short
#check ShortOrder.rate
#check ShortOrder.F_from_E2
#check WordScan.Backend.deadline_iff
#check ShortOrder.frozen
```

## 独立复核

```sh
lake build BitRace.ShortOrder
python3 tools/short_order.py --bits 2048
python3 -B -m unittest -v tools.test_short_order
bash tools/bit-race-d3/check.sh
```

[核对程序](../tools/short_order.py)用整数运算求每个小素数所需的最小费用，再与 Lean 的阶梯常数对照。脚本的分组检验在 $5\le p<2000$ 的 301 个素数上取 $1\le x<\lfloor\sqrt p\rfloor$，逐个检查小阶组、乘积范围和每个乘积的表示数。这些小例检验计数论证，不使用大位长概率结论。

当 $b=2048$ 时，估计的不等式指数差为 29，$U=2\,808\,074$、$V=2\,804\,028$。取 $a=0$，在覆盖与 E2 同时成立的假设下，制证的期望费用小于 $328241152/117$ 步。这个数包含失败尝试和重试，不能据此断定具体机器已经胜出。
