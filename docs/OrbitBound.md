# 哪些轨道可以在建表前排除

[Lean 入口](../BitRace/OrbitBound.lean) · [算术筛选](../tools/orbit_bound.py) · [边界与反例](../tools/test_orbit_bound.py)

**判断标准**　令 $b$ 为奇输入 $n$ 的位数。对通过现有 `Sign.Network.Valid` 和 `Sign.End` 的网络，若 $b\ge131072$，纯二次特征留下的周期严格大于 $2^{32748}$。把各个模数的结果合并，只能减少重复的见证，无法让逐项遍历符合费用界。这个结论允许任意多行独立二次特征和任意次合规的奇偶对齐。

## 怎么筛

设 $H$ 为合并模数，$d=\operatorname{ord}_H(n)$。从 $e=2$ 开始，对每个标量叶和标量交叉检查的模数 $h$，将 $e$ 更新为它与 $\varphi(h)/\operatorname{ord}_h(n)$ 的最小公倍数。符号行和奇偶对齐不追加因子。若 $20\,\mathrm{size}(b)e\le b$，整条轨道的长度就已经超过两个费用上限。这个规则可在设计阶段排除逐项访问候选。运行中若要实际计算这些量，还需另计其费用。

| $b=131072$ 时的标量指数 | $e$ | $d$ 的严格下界 |
| --- | ---: | ---: |
| 无 | 2 | $2^{32748}$ |
| 4 和 6 | 12 | $2^{5444}$ |
| 6、9 和 11 | 198 | $2^{317}$ |
| 364 | 364 | $2^{168}$ |
| 365 | 730 | 这条规则不判定 |

表中较一般的数值由下文的 `bit_limit` 代入 $H.\mathrm{size}\ge65536$ 得出。`boundary` 对任意 $b\ge131072$ 直接给出第一行，`gate` 核对首个位数的 $364$ 界。

## 保留单位幂的理由

[局部商群](../BitRace/Replay/PowerClosed.lean)的阶整除 $e$，于是每个单位的 $e$ 次幂属于 $n$ 生成的子群。对[二次特征表](SignBasis.md)，奇单位的偶次幂没有负号。由表的满射性只能落在空行对应的陪集。若用两个负特征对齐指数，两边的指数都得是偶数。配合原有的公共模数、[标量交叉条件](../BitRace/Replay/PowerMerge.lean)和中国剩余定理，就得到

$$
  \forall x\text{ 为奇数},\quad \gcd(x,H)=1
      \implies x^e\in\langle n\rangle\bmod H .
$$

[网络归纳](../BitRace/Replay/PowerGraph.lean)记为 `Lower.network`。这里只用了商群和局部有效性，没有假定 $n$ 是素数。

## 轨道计数与费用

取 $a\ge32$ 且 $ae<H.\mathrm{size}$。所有 $a$ 位素数中至多有 $H.\mathrm{size}$ 个整除 $H$。其余素数的 $e$ 次幂严格小于 $H$，彼此不同，都在轨道内。用项目已有的素数计数定理，[得到](../BitRace/Replay/PowerRange.lean)

$$
  2^a < 6a(d+H.\mathrm{size}).
$$

[两类终检](../BitRace/Replay/PowerTraffic.lean)都给出 $b\le4H.\mathrm{size}$。当 $20\,\mathrm{size}(b)e\le b$ 时，上式迫使 $d>2b^2$。带符号的 `Centred.Form` 要求 $n^2\equiv1\pmod H$，从而 $d\le2$，故只剩 $n<H^2$ 的 `Clean` 情形。此时取 $a=\lfloor(H.\mathrm{size}-1)/e\rfloor$，[指数下界](../BitRace/Replay/PowerExact.lean)是

$$
  d>2^{a-\mathrm{size}(a)-4}.
$$

[真实计时接口](../BitRace/Replay/PowerClock.lean)把“这次步数至少等于周期”明确列作 `Visit` 的一部分。`no_due` 表明，在带标记缩放的活跃路径上，若本次真实步数满足 `Visit`，连附加常数 $c\le b$ 的 `Engine.Due` 都无法成立。`no_retry` 允许成功叶使用不同的网络，若每个成功叶都满足 `Visit`，即便所有失败叶都免费，原来的加权 `Tree.Pays` 仍失败。

**边界**　`Clean` 是数学命题，单凭该命题不推断具体程序逐项扫描。批量排除、隐式求解、不同终检、用大指数条件打破单位幂包含关系，都需要独立分析。此处也没有给出任意判素程序的通用下界。

## 给 E3 的防误用样例

- $n=71$，模 5 和 7 的指数为 4 和 6。取最大值 6 就会漏掉条件，取最小公倍数 12 才能保证包含关系。
- $n=7$，模 5 和 13 的指数都是 1，合并到 65 时指数为 4。忽略额外交叉检查会错用 $e=2$。
- $n=409$、$H=120$ 的四行特征虽将单位分为 16 个陪集，所有单位平方仍进同一条轨道。

```sh
python -m tools.orbit_bound
python -m unittest tools.test_orbit_bound
```
