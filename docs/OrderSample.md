# F · 一段随机串与固定的输入扫描器

[团队进度](worklog/2026-12-12-bit-race-f-progress.md) · [完整入口](../BitRace/OrderRace.lean) · [共同的 E0a、E3 接口](../BitRace/OrderHandoff.lean) · [常数消除](FixedSlack.md)

## 当前可用的结论

给定已认证的素数阶 $q$ 和分解 $p=qu+1$。在素数输入上，若核心能接受每个满足 `Evidence` 的非平凡阶元，则可以从一段均匀随机串直接构造底数，无需在候选底数中搜索素数。这个结论不保证 $q$ 存在，也没有把计算和认证 $q$ 排除在时钟之外。

[原接口](../BitRace/EF/Criterion/OddRoute.lean)对选定的 $k$ 规定 $z=\lceil b/(4k)\rceil$、$j=(k+2)z$ 和 $2^j\le q$。新分支直接沿用该条件和原有的 `Evidence`，保留原两字路线。两种新宽度适用于不同的实现。

| 方式 | 位数条件 | 2048 位时的随机位数 | 额外假设 |
| --- | --- | ---: | --- |
| `routeBits` 精细宽度 | $b\ge256$，$2\le k\le6$ | $k=2,3,4,5,6$ 时分别为 540、625、668、692、708 | 程序要自己取得相应长度的随机字，装载须计费 |
| `WordScan.width` 固定扫描 | $b\ge1024$，$2\le k\le6$ | 769 | 已有固定有限控制程序，无需预知 $b$ 或 $k$ |

两种路线都给出失败概率小于 $1/(2b)$。在 E2 允许固定额外开销 $a$ 时，精细宽度的收益证明可取 $b\ge256+2a$，固定扫描器可取 $b\ge1024+2a$。这些是证明的充分起点。

## 抽样和证明

将 $d$ 个按低位在先排列的随机位记为 $w$，赋予它高位 1，得到整数 $x\in[2^d,2^{d+1})$。不同字对应不同的 $x$。在素数 $p$ 上，$x^u\not\equiv1\pmod p$ 时，$x^u$ 的阶恰为 $q$。由群友的 `projection_iff`、`power_of_exact` 和 `screen_complete`，此时具有符合要求的算术证据。后端必须保证这些字会被接受。

取 $N=2^d$。假设 $4N^2\le p$ 且 $256b^4u<N^2$。令 $A$ 为失败底数集合，所有元素都是 $u$ 次单位根。考虑所有有序对的比值。

1. 模 $p$ 的比值也是 $u$ 次单位根，所以最多有 $u$ 种。交叉乘积小于 $p$，模相等可以还原为整数等式。
2. 在最大公因子不超过 $K$ 的有序对中，一个比值和一个最大公因子唯一决定一对整数。这样的对不超过 $uK$。
3. 公因子大于 $K$ 的对数记为 $H_K$。按公因子分组递降归纳给出 $KH_K\le4N^2$。

因此 $K|A|^2\le uK^2+4N^2$。代入 $K=32b^2$ 得 $2b|A|<N$。这些计数只用于证明，不需要机器枚举有序对。见 [Ratio](../BitRace/Replay/Ratio.lean) 和 [ShortSample](../BitRace/Replay/ShortSample.lean)。

精细宽度取 $d=\lceil(b-j+8+4\,\mathrm{size}(b))/2\rceil$。固定扫描取 $d=1+\lfloor3b/8\rfloor$。若 $s$ 是成功概率，所有叶均包括在费用中。由 $U-V\ge2b-125$、$U\le b^2$、$|w|\le b-2$ 和 $2b(1-s)<1$，可将 E2 的上界转成 F 的严格不等式。详见 [OrderCost](../BitRace/Replay/OrderCost.lean)。

## 后端接线和费用

[WordScan](../BitRace/Replay/WordScan.lean) 每读一个整数位就压入 A 栈，相位累加 3，每跨过 8 就读取一枚随机位压入 B 栈。读到整数结束标记后再取一位随机数并压入前导 1。整数带已空，A 栈是 `n.bits.reverse`，B 栈是 `true :: w.reverse`，即底数的高位优先表示。

[WordMachine](../BitRace/WordMachine.lean) 中的 `Backend.run` 要求从这两个真实栈帧出发执行。后端在自身停机前用 $W$ 步。读取、压栈、结束标记和停机全计入后，得到

$$
g=2b+3d+W+3,\qquad v=2b+2d+W+4.
$$

若 $b=2048$，$d=769$，则 $g=W+6406$，$v=W+5638$。在不使用固定额外误差时，核验要严格低于 2,804,028，故 $W\le2,798,389$。错误尾串保留相同核验成本，截断串不会更慢。

- E0a 端需给出可靠性、小输入和真实的后端轨迹。
- E2、E3 分别在素数和非素数上给出 `Backend.Deadline`，可使用不同常数。对每个完整字追加一位即得到同耗时的拒绝串。
- F 端的 `Backend.rate_to_F` 只用 E2 和覆盖条件。固定大阶不适用时必须另给覆盖率证明，不能默认成功。
- [两条幂链的限制](../BitRace/Replay/OrderLimits.lean)仍然存在。若按两条加法链分别投影和验根，长度之和至少为 $b-1$。若每次写满 $b$ 位，仅写入就超支。只缩短随机串仍不足以证明完整运行时间。

## 复验

```sh
lake build BitRace.OrderRace
python3 tools/order_sample.py --bits 2048
python3 tools/order_examples.py
python3 -B -m unittest -v tools.test_order_sample
bash tools/bit-race-d3/check.sh
```

[样例](../tools/bit-race-replay/order-examples.json)由[独立整数检查脚本](../tools/order_examples.py)复核。16 个素数样例覆盖 256、320、512、2048 位，另有 5 个合数通过初始阶检查而在判别式处被拒绝。对 $q$，脚本检查 $q-1$ 的二幂因子及半幂等于负一。对 $p$，脚本重新投影并核验平方或立方门槛。这是有限数值测试，不能代替对所有输入的 Lean 证明，Python 耗时也不是双栈机运行时间。
