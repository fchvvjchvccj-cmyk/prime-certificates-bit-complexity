# E0a　把选中类写入首列，并保留完整重放与重试

母题 `L-prime-certificates-faster-uniform-bit-race`。继 [原门禁与部分分解](E0a-octant.md)。本阶段独立研究入口为 [FocusRace](../BitRace/FocusRace.lean)，不改冻结机器或母题。结论分为已经接通的原字长前端、任意短字的计数定理和对已知长幂实现的条件排除。尚无全域达标的后继。

## 1　把八选一变成同一类的均匀样本

以前的 `Octant.Trial` 先做五次模乘，再看标记整数 `X` 的第 3 至 5 位，只有目标类复位进入后继。现在先强制改写这三位，目标仍是由模数最低 K 位决定的任意函数。原输入、原字低位优先，`X=8·prepend(z,1)+3`。替换 z 的低 r 位得到 y，`Y=Marked.base y`。令 `N=⌊(b+K+1)/K⌋`，`R=2^(KN)`，送检的底数为 `Y R⁻¹ mod n`，只对达到门槛的大奇数使用。

```text
读整数和原始选择串 z，复制选择时仍按整个 z 付费
小输入查固定表，大偶数拒绝
以 X 装五轨，在首次平方的前向整理中
  从首列取 n 的低 K 位，同时在两个被用到的副本上改写 X 得 Y
  从第二列开始保持所有高位
五次模乘所作检查全部基于 Y
若低阶前筛命中则拒绝
否则以五轨 ready(n,Y)、另一栈与输入带均空交给同一个选中类后继
```

[FocusWord](../BitRace/Replay/FocusWord.lean) 的 `Rewrite` 要求 `need≤K`、长度不变和高位商不变。`set` 的具体实现要求 `r+3≤K` 且 `r≤|z|`。每个目标类等长字有且只有 `2^r` 个原像，重写不动点就是原先选中的那些字。[FocusMass](../BitRace/Replay/FocusMass.lean) 的 `exact_count`、`source`、`pull` 将对原像集合的概率问题变成对不同输出字的计数。多出来的原像不能当作更多不同的群元素。特别地，旧字通过前筛不代表改写后也通过，证明用的是新字重新筛。

[FocusPass](../BitRace/Replay/FocusPass.lean)、[FocusEngine](../BitRace/Replay/FocusEngine.lean) 在同一首列转移中改写，真实栈指令零增量。`Engine.run_core` 从 A 栈逆序整数与 B 栈逆序标记整数起算，内部经过小数、偶数和奇数分派。令 `P=Engine.pack K b w`，`A` 为抽样读入的费用加最终核心停机 1 步，`T` 为从复位帧起的后继步数，不另加后继停机。E0b 只复制原始选择，E0c 按实际经过的路径收费。

| 路径 | 核心时间 | 制证时间 | 核验时间 |
| --- | ---: | ---: | ---: |
| 小输入含 1 或大偶数 | A+3b+2 | A+3b+2+w | A+3b+3 |
| 大奇数前筛命中 | A+P | A+P+w | A+P+1 |
| 素数选中成功及其尾串拒绝 | A+P+T | A+P+T+w | A+P+T+1 |
| 素数后继失败或合数未提前退出 | A+P+T | A+P+T+w | A+P+T+1 |

甲、乙两条后继路径的 T 各取自己的实付时间。失败时不能用成功平均时间代替。原字长 `w=1+⌊3b/8⌋` 时 `A=2b+2w+6`，`H=A+P+w=Dispatch.fixed K b`。同一后继从原 `H+T+9≤V+c+w` 变为 `H+T+1≤V+c+w`，不再执行独立门禁。更大的收益来自失败质量。每个充分大的素数上，若原目标类里所有前筛失败和后继失败合计乘 `16b` 小于 `2^w`，改写后的失败比例严格小于 `1/(2b)`。`Octant.Trial.risk_wins` 给出一个充分条件，仅需覆盖该类中 `great` 的字。它保留原 `great` 定义，不自动放宽到其他阶门槛。

[FocusDeadline](../BitRace/Replay/FocusDeadline.lean) 的 `Timed.iff_due` 包括全部完整叶，`Timed.bound` 还控制缺位和尾位。`Timed.pays` 把失败尝试的复制和执行计入制证，`Timed.frozen` 在同一后继可靠、每个大素数失败率受限且逐字满足素数与非素数的 `Due` 时推出冻结目标。要求固定偏移 a、c 与输入无关。原字版 [FocusFinish](../BitRace/Replay/FocusFinish.lean) 的 `focus_frozen`、`wins_frozen` 已包含具体抽样表，`Half.Selected.wins`、`full_due` 可接已有成对提取器。上述都是充分条件，后继本身仍待构造。

## 2　资料启发的短整数乘积计数

资料中的素数乘积想法需要先取得足够多的小素数。这里将不同素数的乘积改成任意短整数的乘积，用有序分解数上界弥补唯一性损失。令 `c=R⁻¹` 固定且非零，坏字满足 `(cX)^d=1`。按 `τ(X)≤B` 和其余整数分组。重组用 `Στ(X)≤W·2^W`，`W=w+4`。轻组 A 的 `k=2^h` 重乘积若小于 `Qp`，则

```text
|A|^k ≤ B^(h k) · Q d
```

每个二叉合并节点的原像数不超过所得整数的约数个数。沿同一深度相乘，所有约数上界之积不超过 `B^k`。末端每个商只需数一个乘法陪集的至多 d 个根。该证明允许不同乘积模 p 相等。具体见 [RootPower](../BitRace/Replay/RootPower.lean) 的 `Light.doubling` 和 [RootRate](../BitRace/Replay/RootRate.lean) 的 `either_kernel`。前筛命中与首投影为一合并到 `12d` 的核，不需要两者互斥。

若 `p−1=T²v`、`v<T`，则 `d=vT` 的位长至多 `⌈2b/3⌉`。[RootWidth](../BitRace/Replay/RootWidth.lean) 的 `short_room`、`logarithmic` 在 `b≥131072`，`r≤size(b)`、`D≤3b/4+6` 时给出显式计数宽度至多 `24s²+56s+80`，`s=size(b)`。`SquarePart.Tiny.focused` 对任意可行的改写目标证明前筛和首投影的总失败比例小于 `1/(2b)`。没有在冻结机器上分解 X、计算约数个数或按根分组。

主仓 `R0039` 第十轮 [Solo](../lean/RaceSoloTest.lean) 的合格条件为 `n−1=EQ`，`E=rq^j`，`Q=q^s`，`s>0`，q 已认证为素数。`H=q^(j+1)` 满足 `H³>n` 才适用对应排除窗。要用这里的首投影位数界，另需 `Q³>p`。[SoloMarked](../BitRace/Replay/SoloMarked.lean) 的 `period_bits`、`half_eq` 和 [SoloSamples](../BitRace/Replay/SoloSamples.lean) 的 `good` 把真实标记、固定缩放和前筛一起计入。改写 f 位、质量预留 s 位时以 `r=f+s` 算参数，改写后保证 `2b·2^s·#坏字<2^w`。在 `b=131072`，`f=3` 时，`s=0` 得 1014 位，`s=2` 得 1667 位。这两个数在本阶段属于计数上界，非实机已发选择数。仅有 `H³>p` 的输入保留旧分支的前提，不能套此率。

## 3　部分分解的末次检查及缓存平方

[CoverVisible](../BitRace/Replay/CoverVisible.lean) 和 [CoverFree](../BitRace/Replay/CoverFree.lean) 对主仓 `R0040` 的第九轮判据给出 `PlusTrace.Cover.Free.check_eq`、`choose_eq`。`Part n r l` 允许 `r` 与已认证素因子表的乘积有公因子，表内也允许重复。保留总幂、剥除和各次差值乘积。只要末积非零，就有一个素幂分量上该乘积非零。各项在这个分量上同时非零，结合总幂与几何和，在同一素因子上恢复所需的阶。若为合数且阶的立方超过 n，两行排除必命中。因此末次最大公约数可以换成模 n 非零判断，冗余代表仍需辨别 0 与 n。没有省去因子获得、验真、乘积更新及排除费用。

主仓 `R0041` 第十三轮 [LucasCache](../lean/LucasCache.lean) 的 `batch` 要求三轨预装、`4n≤R`、奇 n、`N>1`、`x<2n`、`x≡Rg mod n` 和 B 栈预置 L−1 个真位与一个假位。固定缓存 h 列时，连续平方单段费用

```text
2(3K+2)h + ⌈LN/2⌉ ((12K+8)(N−h)+4) + L
```

该式含段首尾缓存读写与读控制带。需要中途比较、普通乘法、共享输出时必须切段。五轨到三轨、保留底数、装带、检查与退出另算。K=16384、N=9、h=1 时，原两档预算的单段上限为 1310 和 1429 次。沿用原字长且只按 `H+T+1≤V+w`，忽略其他后继费用时最多 1594 次。新字长必须重算。

[CacheBill](../BitRace/Replay/CacheBill.lean) 的 `cached_first`、`cached_last` 要求 `2h≤N` 和对应操作确实付费。若实际构造的投影或回验指数小于 `2^(J+m+1)`，J 为所有平方段长度之和，m 为另有证明每次实付至少 `3KN²` 且费用不重叠的操作数，则只算首投影有 `2t≥23b²`，只算回验有 `2t≥15b²`。普通二进制逐平方可取 m=0。此结论不排除其他算法、提前拒绝或消去长链。

## 4　资料边界

- [磁带乘法形式化范围](https://github.com/openai/math/blob/main/lean/docs/109.md) 区分固定多磁带算法和以 Weak ETH 为前提的下界。即使独立乘法很快，传到双栈和对整条模幂累加都需要单独论证。
- [ABC 手稿](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex) 所涉及的不同素因子乘积界不能替代快速找到并验证一个可用素因子的算法。[ERH 手稿](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex) 和 [Lamzouri、Li、Soundararajan 的定理 1.1](https://arxiv.org/pdf/1309.3595#page=2) 提供小见证的研究线索，存在性与当前低位固定分布上的成功率仍需区分。
- 只核对了相关陈述和使用范围，未在本地项目中独立认证外部手稿。计数与重放证明均未引入这些假设。外部思路的改造和本项目的常数由本树单独负责。

## 5　复验记录

提交前代码树 `R0042`。云端数据盘目录 `${WORKDIR}`，输入归档 `inputs/e0a-focus.tar`，SHA-256 `原校验值已省略`。在 `work` 使用盘上 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，运行命令如下。

```sh
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true BitRace/FocusRace.lean
bash tools/bit-race-d3/check.sh --replay
```

构建 1063 项，审计 532 个模块、14037 个声明、8 项冻结核对，含审计入口共 533 次内核重放通过。公理依赖只有 `Classical.choice`、`Quot.sound` 和 `propext`。日志 `logs/build-focus.log`、`logs/strict-focus.log`、`logs/replay-focus.log`。恢复副本 `focus-snapshot` 已按 `checkpoints/focus.sha256` 和 `checkpoints/focus-audit.sha256` 复查。研究树含对照和审计依赖，尚未按研究台 64 模块上限裁剪。
