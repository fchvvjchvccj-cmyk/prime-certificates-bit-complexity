# F 新路线 · 公共前缀只运行一次

[原题](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) · [Lean 入口](../BitRace/Generator.lean) · [E 端交接](E0-handoff.md) · [随机重放基线](Replay.md)

**适用范围**　同一段确定性计算之后，核验端依据一位证书选择两个充分判据中的一个。二者都可靠，接受集合的并恰为素数集合。若先试第一条失败，可以从失败时的实际状态转向第二条。后者必须与从分叉点直接运行第二条得到相同的判定结果。

**已证明**　对满足该接口的程序，生成端不需要随机抛币，素数上成功概率为 1，失败叶的费用为 0。一次尝试内第一条判据失败的费用全部保留。核验代码、答案、时钟和预算范围不变。原来的随机路线继续适用于无法续算的程序。

**仍然开放**　需要一台在完整逐位模型上严格达标的具体机器。下列等价式缩小了需证明的速度条件。已有多项式判素器只用来验证两种制证方式的相对成本。

## 给协作者的最小交接

1. 两边先共同约定 [`Fallback.Fork`](../BitRace/Replay/Segments.lean) 中的固定控制表、入口、公共前缀和两条确切执行路径。对全部自然数证明两条判据的并恰好覆盖素数。
2. **E 端**证明足够大位数上 $A+\max(L,R)+3<V(b)$。所有预算内证书的最坏时间恰由两条拒绝串 `[false,false]` 和 `[true,false]` 覆盖，位序是实际读入顺序。定理见 [`two_probes`](../BitRace/Replay/FallbackBounds.lean)。
3. **F 端**证明第一条拒绝时第二条程序能正确续算。若已知两次执行时间相同，只需在第一条拒绝的素数上证明 $\min(L,R)\le b+C$，其中 $C$ 与输入无关。若时间不同，则使用下面的精确余量。
4. 若第一条可能破坏输入或栈，可在 [`Mask.region`](../BitRace/Replay/FallbackFrame.lean) 中标记第二条会读取的带子。只需在这些带上保持一致，控制表还须在该区域内闭合。程序计数器显式切到第二条入口。该条件推出 $W=R$。如未能证明隔离，必须给出实际续算路径和步数。

## 首次计时

| 符号 | 含义 |
| --- | --- |
| $A$ | 两条判据共用的前缀指令数，不包含读取选择位 |
| $L,R$ | 从分叉点分别直接执行第一、第二判据的指令数，均不含终止指令 |
| $W$ | 第一条拒绝后，从剩余输入及当前两栈执行第二判据的指令数，不含终止指令 |
| $H$ | 最坏核验时间 $A+\max(L,R)+3$。三个额外步骤是选择位读取、结束标记检查、停机。 |

编译时把第一条的首指令放入分叉状态。第一条成功就在其终止位置写出 0，再执行成功停机。第一条失败就在该位置写出 1，同时跳到第二条入口，不额外读取选择位。两条均失败时允许写出 1，最终成功标志仍为假。控制表只使用有限状态，不查询输入的位数或素性。

由 [`Scheme.fuel`](../BitRace/Replay/FallbackFuel.lean) 可知任意给定步数下的返回值。首停时间为

$$
g(n)=\begin{cases}
A+L+2 & \text{第一条成功},\\
A+L+W+2 & \text{第一条失败}.
\end{cases}
$$

对素数 $p$ 有 $G(p)=g(p)$。[`all_parts`](../BitRace/Replay/FallbackBounds.lean) 取 F1 的下界为 1，F3 的上界为 0，F2 使用精确的 $g(p)$。因此仍须验证费用条件 `Balanced`，也就是 $g(p)<U(b)$，不能从三项接口本身断言获胜。

## F 只剩哪些素数

已知 E2 后，对每个足够大的素数，$H<V$。设 $\Delta=U-V$，$s=V-1-H$。$s$ 是仍可用的整数步数。

- 第一条成功时 $g=A+L+2<H$，F 已成立。
- 第一条拒绝时，F **等价于** $L+W\le\max(L,R)+\Delta+1+s$。
- 当 $W=R$ 时，条件恰为 $\min(L,R)\le\Delta+1+s$。较短的一条可以随输入改变。

见 [`generator_iff_room` 和 `generator_iff_shorter`](../BitRace/Generator.lean)。这一步只需要素数上的拒绝界 E2。E3 仍是完整母题的一部分。

[CM 的已证下界](../BitRace/Replay/Gap.lean) 给出 $\Delta\ge2b-125$。因此，若 $W=R$ 且较短测试不超过 $b+C$，则从 $b\ge C+124$ 起就够用。更一般地，对某个固定正整数 $k$，额外工作满足 $k(L+W)+b\le k\max(L,R)+2kb+C$ 时，可取起点至少为 $124k+C$。其他正确性和速度证明有各自的起点，合并时取最大值。

## 与同一核验机下的公平随机方案比较

公平随机方案每次执行一次公共前缀，然后随机选择一个测试，同时写出选择位。若恰有一条成功，包含重试的期望为 $2A+L+R+6$。

| 成功模式 | 公平重试期望减去新成本 |
| --- | ---: |
| 仅第一条成功 | $A+R+4$ |
| 仅第二条成功 | $A+R-W+4$ |
| 两条均成功 | $(R-L+2)/2$ |

[三个等式或比较](../BitRace/Replay/FallbackCompare.lean)表明，固定先试第一条未必更快。两条都成功且 $L>R+2$ 时，公平随机更省。若 E2 成立，新方案在这种情形下仍满足 F。

[已构造的正确实例](../BitRace/Replay/FallbackExample.lean)把现有多项式判素器放在公共前缀，并利用读取整数的过程记住次低位。两条测试分别接受次低位不同的素数。两台生成机对应的核验机完全相同。若 $u$ 是压缩后的判素时间，公平抽取的期望为 $2(u+2)$，新生成机为 $u+1$。这个实例只说明重试成本可以确实被消除，判素本身没有提速，与原先的确定性一位方案处于同一时间水平。

## 严格边界示例

以下是费用模拟。2048 位时取 $A=2799000$、$L=4047$、$R=5024$，只有第二条接受。此时 $H=2804027$，恰为最后一个合法核验时间。

| 续算 $W$ | 公平重试 $G$ | 新生成 $G$ | $U=2808074$ 下的结论 |
| ---: | ---: | ---: | --- |
| 5024 | 5607077 | 2808073 | 严格通过 |
| 5025 | 5607077 | 2808074 | 相等，失败 |

```sh
python3 tools/fallback_costs.py 2048 2799000 4047 5024 5024 01
python3 tools/fallback_costs.py 2048 2799000 4047 5024 5025 01
```

最后两位参数分别表示两条测试是否接受。`01` 表示仅第二条接受。模拟不提供真实判素程序或全输入的复杂度证明。

## 复验

```sh
lake build
lake env lean tools/bit-race-replay/CheckFallback.lean
bash tools/bit-race-d3/check.sh
python3 -B -m unittest -v tools.test_fallback_costs tools.test_replay_costs tools.test_bit_race_costs tools.test_lucas_shared_powers
```

[解释器回归](../tools/bit-race-replay/CheckFallback.lean)故意让第一条测试多消耗一个整数位。第二条只读 B 栈，故无需倒带。它检查首次命中、续算成功、两边拒绝以及少给一步的情形。这个小型布尔程序仅用于测试编译器。

```lean
import BitRace.Generator
open BitRace.Replay.Fallback

#check Scheme.verifier_unchanged
#check Scheme.generator_iff_room
#check Scheme.generator_iff_shorter
#check Scheme.boundary_2048
#check Fork.resume_same
#check Fork.frozen_of_one_linear_test
#check Tagged.unconditional_pair
```
