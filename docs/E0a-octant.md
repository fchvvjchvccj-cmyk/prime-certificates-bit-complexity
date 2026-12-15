# E0a 的三位分流、双投影和跨平方段

母题 `L-prime-certificates-faster-uniform-bit-race`。本阶段在 `R0072` 上增加独立入口 [OctantJoint](../BitRace/OctantJoint.lean)。只在本地分支 `研究版` 保存。以下接口、数学判据和时钟分别验证。尚无一张对所有输入都满足这些假设的有限控制表。

## 1　可直接交换的接口

* F 端来自 [R0073](OctantRace.md)。取该提交相对 `R0021` 新增的 22 个 Lean 文件，包含 `SignedRace`、`BoxRace`、`CutRace`、`OctantRace` 及依赖。按 Git 对象核对原文，新增注释改为中文。已有的四个 Signed 和三元积依赖沿用本分支。选中前筛前全部等长字的八分之一。
* [OctantLink.selection](../BitRace/Replay/OctantLink.lean) 对每个输入、每个字都给出 `Octant.pick f n z = Eighth.keep (f (digit K n)) z`。`X=Marked.base z=8·prepend z 1+3`，低三位恒为 011，真正参与分流的是 `(X mod 64)/8`。列标记另占一位。允许目标依赖模数最低 K 位。`tag` 给出固定目标的共同编码，`same` 对共用编码及同一个后继 J 证明逐字结果相同、选中耗时相同、未选中不更慢。任意旧 `Ext` 都须先证兼容或支付转换费。两个门不串联。
* [HalfTrial](../BitRace/Replay/HalfTrial.lean) 的 `Frame.Factor.Half.Selected.trial` 使用参数化 `Octant.codec`，从五轨恢复帧直接执行固定 q 的成对提取。后继只需在选中且实际达到的帧给出 `Runs`。`due` 保留逐字剩余期限，`safe` 的回退分支仍需另证可靠。`risk` 要求在命中时实现 `SquarePart.probe`，只保证命中素数上的失败率。
* `K≥16384`，`M≥8K`，`b=n.size≥M`，`N=⌊(b+K+1)/K⌋`，`R=2^(KN)≥4n`。五模乘前筛按 `g=XR⁻¹ mod n` 和 `g^12 X≡X` 分流。`Frame.ready` 在 A，B 和整数带均空，已用完 `ℓ=1+⌊3b/8⌋` 位选择。后继不得假设另有整数带、因子、幂值、装好的三轨或控制带。

## 2　制证重试和三条路径

[FrameTight](../BitRace/Replay/FrameTight.lean) 的 `Dispatch.compressed` 对原抽样给出公共制证费用 H，包含停机、全部选择及复制。令 `C=(20K+8)N+4`，

`H=(5N+⌊(ℓ+4)/K⌋+7)C+13b+4ℓ+24+3(5K+2)N`。

`upper` 与 `tight` 给出 `KH≤159b²` 和 `103H≤b²`。表中 T 为通过门后实做的总步数增量。若用 `Half.Selected`，T 包含 `(⌊ν_q(n−1)/(2j)⌋+3)C` 和后继增量，j 是 `q²` 的整块跨度，q 是预置素数且 `q≤2^64`。未通过前筛时没有门禁步骤。

|实际叶|单次制证费用 g|核验 v|约束|
|---|---:|---:|---|
|素数选中且成功|H+8+T|g−ℓ+1|追加尾位同耗时拒绝，纳入 E2|
|素数失败|前筛 H，漏选 H+2 至 H+4，选中 H+8+T|g−ℓ+1|选中失败按逐字 `MissDue`，全部计入 F|
|奇合数|同上三种分支，均须拒绝|g−ℓ+1|选中后逐字 `H+T+9≤V(b)+c+ℓ`|

小输入走有限查表，含 0 和 1，充分大的偶数走原早拒。表格适用上面的标准重放。约束内的固定余量 a、c 与位长无关。制证费用表示完整叶，缺位拒绝用原重放定理处理。

[OctantLate](../BitRace/Replay/OctantLate.lean) 证明若选中而失败的质量为 y（含前筛损失，分母是全部字），选中成功 T≤s，选中失败 g≤U，则

`E[g] ≤ (7/8)(H+4)+(1/8−y)(H+8+s)+yU`。

成功质量恰为 `1/8−y`。`Delayed.Window` 用 `ky<1` 推出单次平均费严格小于 `(1/8−y)U`，已付每次失败后的重试。晚失败允许 `H+T+9≤V+a+ℓ`，a≤M。由 [OctantRoom](../BitRace/Replay/OctantRoom.lean) 的 `all` 得 g≤U。

|全体字中的选中失败率|F 旧档，选中成功及失败的 T|[新档](../BitRace/Replay/OctantProfit.lean)，只限制选中成功的 T|
|---|---:|---:|
|小于 1/128|⌊b²/2⌋|⌊27b²/50⌋|
|小于 1/(2b)|⌊11b²/20⌋|⌊53b²/90⌋|

两档可逐素数选。`Octant.Trial.upgrade` 证明旧条件推出新条件。`late_frozen` 以同一 Trial、可靠性、上述素数条件和非素数逐字期限推出冻结命题。它是充分条件定理。`ShortOrder.Triples.spare_words` 在 b≥131072、4096r≤b 时给出更强的全字计数。真实非零缩放下阶不超过 `2^(⌈b/2⌉+⌊b/4⌋)` 的任意字集 D 满足 `2b·2^r·#D < 2^ℓ`。这一步不要求实际求阶，亦不能单独保证后继存在。

## 3　双投影可以省末次 gcd

第八轮接口来自主仓 `R0037` 的 `lean/RaceDuo*.lean`。新增 [DuoFree](../BitRace/Replay/DuoFree.lean) 与 [DuoSwap](../BitRace/Replay/DuoSwap.lean)。`PlusTrace.Duo.Free.check_eq` 和 `choose_eq` 对所有输入和参数成立。保留普通幂、Lucas 迹、两个网格的全积以及原选字门，只把最后的单位性换成模 n 非零。`uniform` 保留原 Duo 的抽样定理。该全宽抽样的成功率不能直接给标记短字使用。模乘给冗余代表时仍要检测所有零代表。

设 n 为奇合数。取使全积非零的素幂分量 `p^k∣n`。在同一个 p 上令 X 为普通平方的阶，Y 为扩域中 Lucas 根平方的阶。普通的几何和及迹多项式在 2 处的导数提升都用到 `p∤n±1`。重复素因子不能只用从模 p 观察到的一次碰撞。迹等于 2 在非约化环中只推出差的平方为零。[DuoCollision.kill](../BitRace/Replay/DuoCollision.lean) 处理中间下标 d。整列或小下标存在与第零项的直接碰撞，其余 d 同时有 `jL−i` 与 `(j−1)L+(L−i)` 两种表示，两个不同差值相乘消掉平方零因子。[DuoLocal](../BitRace/Replay/DuoLocal.lean) 得到 X>U、Y>V，U、V 可为两种网格边长的平方。

[Free.size](../BitRace/Replay/DuoAny.lean) 允许 p 不是最小素因子。由 `2X∣n−1,p−1`、`2Y∣n+1,p±1` 和 X、Y 互素，补因子也为 1 模 2X，且两个因子之一为 1 模 2XY。故 `(2X+1)(2XY+1)≤n`。`Free.sound` 用 `n<4U²V` 排除合数。原来的显式碰撞表仍然过大，`Duo.table` 的实现限制仍在。

## 4　跨平方与部分分解

主仓 `R0074` 的 [LucasBridge](../lean/LucasBridge.lean) 可对无中途交付的平方段使用。三轨已就位、B 已装 L−1 个真位及一个假位、N>1，奇 n、x<2n 且 `x≡Rg mod n`。一次长度 L 的费用为 `⌈LN/2⌉((12K+8)N+4)+L`。普通乘法、引用中间值和独立检查都要切段，逐次看根仍另计。对切段表 ls，总平方次序之和 j，各段费用之和至少 `6jKN²`。若还有 m 次普通操作，只有另证它们实付至少 `6mKN²` 且与平方不重叠，才可同计。

[BridgeBill](../BitRace/Replay/BridgeBill.lean) 中 `cross_first`、`cross_last` 对 `n−1=T²v,v<T` 分开使用。只要实际执行的次序满足 `vT<2^(j+m+1)` 或 `T<2^(j+m+1)`，首投影或回验各自就至少收取 `23b²` 或 `15b²`。二进制逐次平方可取 m=0。此下界不覆盖缓存列、其他表示、特殊底数、提前退出或消去模幂的方案。K=16384、b=131072、N=9，单段无其他费用的新两档分别最多 1164、1270 次；只按 `H+T+1≤V+ℓ` 为 1417 次。尚未计转换、装带、非平方乘法、末次比较和控制清理。

主仓 `R0040` 的 [RaceCoverTest](../lean/RaceCoverTest.lean) 等 12 个模块已接入。名称按第七轮本地兼容层使用 `EuclidStrip`。`Cover.exactOrder` 在 `n−1=R∏l` 中允许 R 与已知部分有公因子，`shortSieve` 只留两行。费用必须包含请求的因子、验真、全幂和差值。原成功质量来自另一种分布。在短字方案替换它之前须重算。不能从这些结论推出存在足够快的取因子机。

## 5　复验

本地提交前代码树 `R0075`。云端目录 `${WORKDIR}`，运行源码归档 `inputs/e0a-octant.tar`，SHA-256 `原校验值已省略`。恢复副本 `octant-snapshot`，检查点 `checkpoints/octant.sha256` 和 `checkpoints/octant-audit.sha256`，均已在恢复副本复查。Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在 work 使用盘上依赖，保留锁定版本；运行命令如下。

```sh
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true BitRace/OctantJoint.lean
bash tools/bit-race-d3/check.sh --replay
```

构建 985 项通过。审计 493 个模块、13233 个声明、8 项冻结核对，含审计入口共 494 次内核重放，只出现 `Classical.choice`、`Quot.sound`、`propext`。日志保存在 `logs/build-octant.log`、`logs/strict-octant.log` 和 `logs/replay-octant.log`。
