# 正负根判据的统一短字覆盖

[联合定理](../BitRace/SignedRace.lean) · [算术条件](../BitRace/Replay/SignedCoverage.lean) · [余因子门槛](../BitRace/Replay/TripleCut.lean) · [原始字和缩放](MarkedOrder.md) · [后继费用](ExactRace.md)

## 允许留下多大的未分解部分

对素数 $p$，记 $b=\mathrm{size}(p)$。沿用固定标记的 $d=1+\lfloor3b/8\rfloor$ 个随机位和任意同一输入内固定的非零缩放 $c$。群友的[正负根判据](../BitRace/Replay/SignedCheck.lean)使用

$$
p-1=2^s u,\qquad u=t\prod_{m\in l}m.q .
$$

表中每个新素数的认证、奇数性和移位互素条件由 `Shift.Source` 列出。允许留下 $t\le2^j$ 不分解。对于下列充分参数，不能同时通过所有合格选择的字合计严格少于 $2^d/(2b)$ 个。表的顺序、移位和合法余因子可依底数而变。

| 位长条件 | 可以取的 $j$ | 示例位长 | 随机位数 | 示例 $j$ |
| --- | ---: | ---: | ---: | ---: |
| $b\ge2048$ | $\lfloor b/32\rfloor$ | 2048 | 769 | 64 |
| $b\ge4096$ | $\lfloor b/10\rfloor$ | 4096 | 1537 | 409 |
| $b\ge131072$ | $\lfloor b/4\rfloor$ | 131072 | 49153 | 32768 |

131072 位时，旧平方门槛只允许 $j=512$。这里扩大了上限，并不保证每个 $p-1$ 都有一个接近上限的合适因子，更不保证能廉价地取得其余因子。前两行是抽样的数学结论。现成的真实装帧与前筛统一机仍要求 $K\ge16384$ 且 $b\ge 8K$。

## 计数证明

令 $W=d+4$，所有标记整数都小于 $2^W$。借用协作者的[平均因子数界](../BitRace/Replay/DivisorMean.lean)，先将因子数超过 $B=2^{5+2\mathrm{size}(b)}$ 的例外控制在 $2^d/(4b)$ 内。余下按缩放后的阶 $r$ 分组。若底数不满足充分条件，则 $r\mid p-1$，且 $r\le 2^{\lceil b/2\rceil+j}$。

[三重乘积](../BitRace/Replay/LightProducts.lean)允许整数积越过模数。记录至多 $Q=2^{3W+1-b}$ 种商，余数乘以 $c^3$ 仍是 $r$ 次单位根。每组中三元组总数不超过 $B^5Qr$。设 $D=\tau(p-1)$，由[按阶合并](../BitRace/Replay/TripleClasses.lean)，余下坏底数集合 $A$ 满足

$$
|A|^3\le D^3 B^5 Q\,2^{\lceil b/2\rceil+j}.
$$

若 $D^k\le2^{C+b}$，则[整数比较](../BitRace/Replay/TripleRate.lean)所需的充分余量为

$$
k(44+13\,\mathrm{size}(b)+\lceil b/2\rceil+j)+3(C+b)<kb .
$$

前两档使用群友给出的 $(k,C)=(10,447)$，最后一档使用我方的 $(13,8532)$。在三个示例位长上，右减左分别为 115、631 和 3558。

## 接近平方根的渐近版本

对任意预先固定的整数 $r\ge2$，令 $k=6r$。当

$$
b\ge2048+(13k)^2+45k+3k^2 2^k
$$

时可取 $j=\lfloor b/2\rfloor-\lfloor b/r\rfloor$，失败率仍严格小于 $1/(2b)$。该充分起点很大。[证明](../BitRace/Replay/TripleLimit.lean)直接估计 $\tau(n)^k$，未引入未证的素因子分布假设。

## 与后端的分工

`Triples.generator` 把上述计数和实际通过前筛的字接回制证期望。`quarter_frozen` 还要求认证器可靠、后继确实执行相应判据、E2 和 E3 满足精确时限。本分支维护覆盖和费用接口。快速模幂实现、正负根判据本身与 E3 对抗验证由协作者继续攻关。我方主攻[固定成功率](FixedFraction.md)下可绕开大指数模幂的判据。

```sh
lake build BitRace.SignedRace
python3 tools/signed_rate.py --bits 2048
python3 -B -m unittest -v tools.test_signed_rate
bash tools/bit-race-d3/check.sh
```
