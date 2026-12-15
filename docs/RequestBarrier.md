# 省掉主幂后，哪些读写仍然太贵

[联合入口](../BitRace/RequestBarrier.lean) · [请求大小](../BitRace/Replay/ReuseLength.lean) · [链长和计时](../BitRace/Replay/ReuseDepth.lean) · [概率下界](../BitRace/Replay/ExpensiveMass.lean) · [与缓存版对照](../BitRace/Replay/ReuseCompare.lean)

## 给主算法的结论

对固定扫描器、满足大阶覆盖的后继以及任意足够长的素数，若制证机达到严格 F，则全部随机字中有一批**实际到达、成功且阶足够大**的字，概率严格超过

$$
\frac13-\frac{11}{b}.
$$

在这批字上，不能同时满足下面三项。

1. 执行了一条成功的 `Reuse.test` 算术请求轨迹。
2. 请求的每个指数都不超过 $2^m$，其中 $m$ 可以依具体路径确定。例如，二进制幂算法的最长链或覆盖这些指数的共享加法链可给出这样的界。
3. 在该路径的真实双栈时钟中，至少支付了 $2mb$ 步。例如每步都读回和写出一个完整的 $b$ 位中间量，并且这些费用互不重叠。

这限定了按全宽搬运的实现。没有证明任意算法必定支付这样的成本。对每一步是否真的读写整行，需要由具体程序的轨迹证明。仅改少数罕见的底数，保留其他成功字的逐层全宽读写，不能解决这里的期望费用问题。

## 与协作者的缓存版逐项比较

`Memo.refines` 保留旧判定和成功时的长消去幂。[`memo_success`](../BitRace/Replay/ReuseCompare.lean) 证明，认证器可靠时，缓存版的成功字也都能通过整除复用版。这里没有要求两份请求表相同。

例如 $n=97,a=5$，请求四个 2。新程序只发出 $5^{48}\bmod 97=96$ 这一项。新程序接受，但不存在一个请求满足 $5^d\equiv1\pmod {97}$。`witness` 和 `no_paid_half` 证明原来的 `PaidPower` 前提在新程序上可以不成立。因此下面单独分析请求指数，不借用这个已失效的前提。

## 为什么仍需长指数

[`large_request`](../BitRace/Replay/ReuseLength.lean) 证明对任何 $n\ge5$，只要程序接受，就有一个实际请求指数 $d$ 满足 $d^2\ge n-1$。这是对任意列表和认证器的结论。设首个合法请求是 $q$，$e=(n-1)/q$。

- 如果剥除了 $q$，余下的总指数 $e$ 必须仍有足够位长，否则马上拒绝。此时 $e^2>n$。
- 如果保留了 2，负一检查仍需请求 $e=(n-1)/2$，且 $e^2\ge n-1$。
- 如果保留大于 2 的 $q$，会请求指数 $e$ 和 $q$。这两次的底数可能不同，但 $e\cdot q=n-1$，故两者中较大者的平方至少为 $n-1$。

因此若所有指数都不超过 $2^m$，则 $b\le2m+2$。计入 $2mb$ 步时，费用至少为 $b(b-2)$。对 $b\ge65$、$C\le b$，已证明这个值超过 $U(b)+C$ 和 $V(b)+C$。若负一分支确实按加法链逐层写满，[`half_write`](../BitRace/Replay/ReuseCompare.lean) 还单独排除了仅一次全宽写出的收费模型。

## 从路径下界到概率下界

设昂贵叶为费用至少 $b(b-2)$ 的所有尝试，概率为 $h$。成功和失败叶都按各自权重计费。若满足 F，则单次尝试的加权总成本小于 $U(b)$ 乘成功率，进而小于 $U(b)$。由 $3U(b)\le2b^2+24b$，

$$
h b(b-2)<U(b),\qquad 3bh<2b+30.
$$

所以廉价叶的总概率超过 $1/3-10/b$。再扣掉严格少于 $1/(2b)$ 的低阶例外，保守取整后仍超过 $1/3-11/b$。已证明所有高阶字都会通过前筛，覆盖条件保证它们成功。这批廉价字不可能支付上述 $2mb$ 步。

对 E2，情况更严格。每个到达字都必须满足时限，单条超时路径就足以否定相应的核验界。[`word_exists`](../BitRace/Replay/ReuseDepth.lean) 在每个大素数上给出至少一个高阶字，[`avoid_one`](../BitRace/RequestBarrier.lean) 将该字接到实际到达条件和核验时限，排除了前筛已经挡住所有这类字的可能。

## 复核

```lean
import BitRace.RequestBarrier
open BitRace.ShortOrder.Prefix.Reuse
#check witness
#check large_request
#check from_chain
#check from_binary
#check two_passes
#check repeated_mont
#check avoid_one
#check escape
```

```sh
lake build BitRace.RequestBarrier
python3 -B -m unittest -v tools.test_request_barrier
bash tools/bit-race-d3/check.sh
```
