# 局部乘积关系与大阶见证

**给协作方**　这里有两种素性判据。第一种允许真正的循环关系，已有小规模实例。第二种已证明覆盖所有满足现有大阶条件的标记字。两种数学检查只用局部乘积等式和整数条件。第二种的存在性证明仍借助群幂给标签赋值。没有证明如何在限时内取得这些标签，特别不能把整张表作为免费的额外输入。

## 1. 任意关系图

给出整数标签 $x_i$。一行 $(a,b,c)$ 检查 $x_a x_b\equiv x_c\pmod n$，其整数行向量为 $e_a+e_b-e_c$。在第一种判据中先验证各标签与 $n$ 互素。对每个素因子 $q\mid n$，标签落在模 $q$ 的单位群中。所有行的整数线性组合都代表乘积为 1 的关系。负系数只在证明里使用。

**行列式入口**　若矩阵 $A$ 为方阵，$r=|\det A|$ 已认证为素数，且某个 $x_i>0$ 满足 $\gcd(n,x_i-1)=1$，则 $r\mid q-1$。因为伴随矩阵恒等式给出 $x_i^{\det A}=1$，这个标签在每个素因子上都不等于 1。若 $1<n<(r+1)^2$ 即可推出素性。见[整数关系](../BitRace/Replay/RelationRows.lean)和[局部检查](../BitRace/Replay/LocalLinks.lean)。计算、认证行列式和取得标签都须计费。

例如 $n=11$，四个标签依次为 $3,4,5,9$。四个检查为 $3\cdot5=4$、$3\cdot9=5$、$4\cdot5=9$、$4\cdot9=3$，全部在模 11 下。行列式为 5，$\gcd(11,3-1)=1$，$11<36$。这组关系含环。小规模搜索对 23、47 分别得到 5 行、7 行的例子，行列式为 11、23。

**一般入口**　允许长方形矩阵。若整数行组合给出 $t e_i-e_j$，则 $x_i^t=x_j$。将指数 $F$ 投到值为 1 的标签，将 $F/r$ 对每个素因子 $r\mid F$ 投到与 1 之差同 $n$ 互素的标签，便得到每个素因子上恰为 $F$ 的阶。可用平方门槛，或配合已有的立方门槛和判别式排除。见[投影证明](../BitRace/Replay/RelationProjection.lean)。非规范图需为行组合提供证明或承担求解与检查费用。

## 2. 有界的规范图

[请求集合](../BitRace/Replay/RelationVerifier.lean)包含 $F$ 和所有 $F/r$。对每个请求 $t$，将 $\lfloor t/2^j\rfloor$ 左右距离至多 2 的自然数放入同一个去重集合，其中 $j=0,\ldots,\mathrm{size}(F)$，并加入 1 到 5。对集合内每个 $c\ge3$ 检查

$$
a=\lfloor(c-1)/2\rfloor,\qquad b=c-a,\qquad x_a x_b=x_c\pmod n.
$$

另查 $x_1x_4=x_5$。由于 $x_1x_3=x_4$ 且 $x_2x_3=x_5$，在单位群内可以推出 $x_1^2=x_2$。随后用归纳恢复全部请求的整数行组合。各行使用三个不同编号，标签数值仍可相同。每个被引用的编号都在集合内，见[闭包](../BitRace/Replay/RelationSupport.lean)、[行组合](../BitRace/Replay/RelationRules.lean)和[结构证明](../BitRace/Replay/RelationGraph.lean)。

设 $s=\mathrm{size}(F)$、$m$ 为不同素因子个数。至多 $6+5(s+1)(m+1)$ 行，亦不超过 $6+5(s+1)^2$ 行。这里统计的是检查条数。每个标签最多还可能需要完整的输入位宽，任意行的模乘也不能按一条真实指令结算。

### 压缩为一次互素检查

[`batch`](../BitRace/Replay/RelationUnits.lean)要求 $1<n$、$3\le F<n$、$n<(F+1)^2$，各标签小于 $n$，$x_0=x_F=1$，并通过全部局部乘积等式。再检查

$$
\gcd\left(n,\prod_{r\in\mathrm{primeFactors}(F)}(x_{F/r}-1)\right)=1.
$$

无需对所有标签分别求 gcd。由 $x_F=1$ 反向沿较大的子编号下降，直到 3，推出 $x_1,x_2$ 都是单位。向前归纳即知所有编号的标签都是单位。终端和等式都不可省略。这里的一次 gcd 只计规范图判据自身，未覆盖 $F$ 的取得与因子认证、前筛、输入输出、控制或其他算法。

## 3. 标记字与费用

对现成恢复帧，保留标记值 $x$ 和缩放 $R$，要求 $x_1R\equiv x\pmod n$。对每个至少 131072 位的素数和满足 `Dispatch.high` 的完整字，[存在性定理](../BitRace/Replay/RelationExists.lean)取 $g=x/R$、$F=\mathrm{ord}(g)$、$x_i=g^i$ 给出合法赋值。[`RelationRace`](../BitRace/RelationRace.lean)证明这些字在选中类上足以给出总漏失率小于 $1/(2b)$，其中 $b$ 为输入位数。这里的漏失只统计选中且失败的字，分母包含全部字。

按[三位分流](OctantRace.md)，若同一有限后继实际求得可靠结果并覆盖这些字，所有选中大素数路径至多使用 $\lfloor11b^2/20\rfloor$ 步，非素数满足 `Due`，便可推出冻结母题。检查器不直接请求大指数模幂。若只是逐行重建已知的长幂计算，仍要支付全部成本。当前瓶颈是找到可以廉价生成、共享和验证的关系，或在不显式生成全表的情况下证明同样的结论。

## 4. 循环图整表的成本

[素行列式图的标签下界](GramRace.md)证明每行三个不同编号、靠素行列式越过平方门槛的方案不能为每个标签都写满一遍输入位宽。这个结论不直接涵盖上面的长方形投影证明。

## 5. 对抗检查与复现

- 可尝试篡改 $F$、遗漏素因子、重排行、将标签改为非单位、全 1 或仅破坏一个投影。主判据的 `primeFactors` 指完整集合，不允许提交不完整的因子表。
- [Python 参考程序](../tools/relation_graph.py)的小循环搜索使用局部乘积和精确行列式。规范图测试由小范围逐乘轨道提供参考值，按位长属于指数算法，不能当作限时制证机。
- [回归测试](../tools/test_relation_graph.py)包括 $2\le n<220$ 的全部单位、平方合数及伪素数、$n=4,F=3$ 的全部标签赋值、编号闭包和价格无关的计数界。

```sh
python3 -m tools.relation_graph
python3 -m unittest tools.test_relation_graph
lake build
bash tools/bit-race-d3/check.sh --replay
```

背景可对照 [Pratt 的短素性证书](https://epubs.siam.org/doi/10.1137/0204018)和[公开的 Isabelle 形式化](https://isa-afp.org/entries/Pratt_Certificate.html)。本仓的时间目标另需给出实际机器、固定抽样和严格的逐路径界。
