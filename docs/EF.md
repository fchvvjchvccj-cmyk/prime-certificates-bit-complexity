# E、F 双人协作手册

[Goldbach 原题](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) · ABCD 基线 · [两题合并证明](../BitRace/Speed.lean)

**E、F 尚未解决。** E 已在 Lean 中拆成三项最坏时间证明。先看下表分工，再决定是否采用随机选择重放。现有 D 证明对应旧机器，更换算法时需要为新机器补齐正确性。

## E0a · 短码与判据

[独立研究报告](E0a.md)给出变长余数的适用条件及指令下界。对于预先给定的底数菜单和短码表，`Criterion.must_escape` 证明同一片廉价成功叶的制证与核验都必须绕开选定的双向存取模式。`Criterion.must_escape_replay` 只需重放计时、E2 和 F。使用 `lake build BitRace.EF.Criterion` 复核。该结果不排除一般判据。

[正向判据和重试分析](E0a-packet.md)给出 `Criterion.prime_iff_packet`。对有已认证大素数因子的分支，`Sampler.near` 把短随机底数的成功质量接回制证不等式，仍需证明后端成功和全叶计时。

## E 的三项证明

三项都使用同一个 `P : EF.Candidate`，包括同一核验程序、返回值 `ans` 和首次停机时间 `v`。每项可独立选择起点 $e_i$，从该位数起对本类**每个**输入证明 $v(n,c)<V(b)$，其中 $b=n.\mathrm{size}$。完整接口见 [VerifierSplit.lean](../BitRace/EF/VerifierSplit.lean)。

| 编号与接口 | 应覆盖的输入 | 先做哪一步 | 验收时最容易漏掉的情况 |
| --- | --- | --- | --- |
| E1 · `EF.AcceptedJob P` | 素数上所有被接受的串 | 数清读两带、读空、栈操作和停机，给出最慢接受路径上界 | 核验机接受但生成器不会输出的串 |
| E2 · `EF.PrimeRejectJob P` | 素数上所有被拒绝的串 | 分开核对缺位、尾串、格式完整却未通过判据的路径 | 只在最后一步失败，或翻转一位后进入另一条合法分支 |
| E3 · `EF.NonprimeJob P` | 每个非素数上的任意串 | 先分早退与走到最后一次检查才拒绝两类，再分别计时 | 不能假定生成器会给出某个因子，也不能用平均错误率 |

`EF.verifierJob_iff_cases` 已证明三项合起来与 E 双向等价。`EF.frozen_iff_verifier_cases` 将它们和同一候选的 F 一起接回冻结原题。起点可取 $\max(65,e_1,e_2,e_3,f)$。E3 的拒绝标志由 `VerifierCorrect` 保证。0、1 和小位数仍需满足 D 的全域正确性。

### 为什么三项可以直接写成任意长度

原题只限时到 `budget b`。对 $b\ge65$，[CMPath.lean](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/CMPath.lean) 给出 $V(b)\le b^2\le\mathrm{budget}(b)$。令 $L=V(b)-2$。若长度 $L$ 的前缀在至多 $V(b)-1$ 步内停机，扣除停机最多还能读 $L$ 位，无法探测这个前缀的结束标记。[`run_append_of_short`](../BitRace/EF/ReadCost.lean) 因而允许在相同步数下追加任意后缀，输出不变。

于是 `verifyAt_iff_short` 和 `verifyAt_iff_all` 证明了三个范围的**整体限时**等价。

- 所有长度不超过 $V(b)-2$ 的串，包括空串和所有较短串。
- 所有长度不超过 `budget b` 的串，即原 E。
- 任意长度的串，即 E1、E2、E3 合起来的范围。

不能只检查恰好 $L$ 位的串，短串可以走读空分支。也不能把 E1 的必要条件 $b+|c|+4\le V(b)$ 当作所有拒绝串的长度上界。例如要在 2,048 位达标，核验最多 **2,804,027 步**，通用检查范围到 **2,804,026 位**，可接受串至多 **2,801,976 位**。原题允许更晚的起点。

### 先选算法，再分头证明

现在还没有通过成本筛选的 `P`。以下三项准备可并行，采用重放方案时再合并。它们不增加原题的速度条件。

| 准备工作 | 具体交付 | 使用方 |
| --- | --- | --- |
| E0a · 充分判据 | 给出一个可在固定有限控制上执行的判据族。对每条成功路径证明素性，向 F 说明哪些素数有成功选择、选择位如何编码、失败最迟在哪一步发生 | E1、E3 和 F 共同筛选，先排除必然超支或缺少素数覆盖的方案 |
| E0b · 核验程序 | 参数化核心表 `K` 和入口。逐指令编译读选择位、缺位拒绝、停机前检查串尾，给出 `ans/v` 和所有输入下的首次停机证明。结合判据可靠性与成功串长度证明 `VerifierCorrect` | E2 和 F 共享同一位序、叶集与错误语义 |
| E0c · 逐指令计时 | 把核心每条路径拆成读整数次数 $x$、选择位数 $r$、两栈指令数 $s$ 和一次停机。无其他操作时 $t=x+r+s+1$，重放限时恰好要求 $x+r+s+3\le V(b)$ | 三项共用同一计费方式。若有额外操作须逐项加回 |

**建议优先做 E0a 和 E0c。** 分别估计最慢的成功路径、素数上的失败路径和非素数上的拒绝路径，先查必需操作是否已超支。若某类路径不存在，就证明该类为空。有限样例只能排查设计，最终要证明所有充分大位数的上界。E0b 可先证明与判据无关的编译引理。候选选定后双方在 `Plan.lean` 统一 `P`，再分别交付三项时间证明。已证明的 `EF.candidate_exists` 不能提供快速算法。

### 重放路线怎样减少分支

从 `GeneratorCorrect` 的前缀无关性和权重和为 1，`leaf_comparable` 已证明每个串都与某个完整叶前缀可比。否则加入该串仍是前缀码，却会使权重和超过 1，违反 Kraft 不等式。

令 $t(n,z)$ 包含核心停机。重放实现还要对**同一台实际核验机**证明 `EF.ReplayTiming P.M t` 的两个字段。

| 字段 | 要证的式子 | 具体处理 |
| --- | --- | --- |
| `full` | $v(n,z \mathbin{+\!+} d)=t(n,z)+1$ | $z$ 是完整叶，$d$ 任意。查一次串尾，非空尾串直接拒绝 |
| `cut` | $v(n,c)\le t(n,z)$ | $c$ 是 $z$ 的真前缀。若第 $j$ 步请求缺失位，下一步拒绝，$j+1\le t(n,z)$ |

这两项只管时间。拒绝标志、接受可靠性和制证成功时核验通过仍由 D 证明。拿到 `ReplayTiming` 后，`verifierJob_iff_leaves` 把 E 等价化为对全部完整叶证明 $t(n,z)+1<V(b)$。`verifierJob_iff_leaf_cases` 允许另按**素数成功叶、素数失败叶、非素数全部叶**并行计时，分类使用 `out` 的标志，包含超预算失败叶。

两套拆法任选其一。比如给成功叶追加一位，所得串由核验机拒绝，属于通用 E2，耗时却由重放的成功叶控制。因此只有整组三项等价。若具体机器没有上述重放性质，直接使用通用 E1–E3。

### 合并示例

从包含 `BitRace/EF/VerifierSplit.lean` 的同一提交开始，原始 `R0220` 只有 E、F 两项接口。建议把通用 E1、E2、E3 分别放入 `BitRace/EF/` 下的 `Accepted.lean`、`PrimeReject.lean`、`Nonprime.lean`，只导入共同的 `Plan` 和所需引理。由 `VerifyProof.lean` 导入三份证明并合并。若采用重放拆法，改用 `verifierJob_iff_leaf_cases` 统一合并三类完整叶。以上文件名供后续开发使用。

```lean
import BitRace.Speed
open BitRace

example (P : EF.Candidate) (h₁ : EF.AcceptedJob P) (h₂ : EF.PrimeRejectJob P)
    (h₃ : EF.NonprimeJob P) (hf : EF.GeneratorJob P) : D3.Frozen :=
  EF.frozen_of_jobs ((EF.verifierJob_iff_cases P).mpr ⟨h₁, h₂, h₃⟩) hf

#check EF.frozen_iff_verifier_cases
#check EF.verifierJob_iff_leaf_cases
```

## 先决定用哪条路线

| 方案 | 两人先共同确定 | 一人负责 | 另一人负责 | 合并入口 |
| --- | --- | --- | --- | --- |
| 一般证书，包括随机制证 | 同一个 `P : EF.Candidate` | E，核验所有预算内证书的耗时 | F，含失败重试的期望制证耗时 | `EF.frozen_of_jobs` |
| 一位证书 | 同一个有限控制表 `P` 和入口 `q` | 对所有输入给出正确的停机轨迹 | 从轨迹中扣除空跳转并给出严格上界 | `EF.frozen_of_trace_jobs` |

**建议第一步**。沿用现有一位封装时，先把候选判定程序写成具体的有限控制表，估算主循环的逐位成本。若其必要操作已超过阈值，先换算法。仅有多项式上界无法判断胜负。若改用可快速核验的其他证书，就按 E、F 分头做。

**分工建议**。熟悉机器构造的一方可先负责控制表与正确轨迹，熟悉费用估计的一方负责逐位计时。若选择一般证书，前者转向 E 的核验流程，后者转向 F 的随机叶成本。两种路线任选其一，不要求同时完成。

## 2026-12-12 · 核验方的可行性评估

建议先在一般证书接口下筛选**可由核验机重放的随机选择**。保留 D3 的一位封装作确定性备选。以下是对 `R0220` 的纸面推导和一个候选设计，尚无满足时限的判素算法，双方也尚未冻结机器。只对明确写出的执行方式给出排除结论。

### 逐位预算

由 [CMPath.lean](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/CMPath.lean) 的 `V_lower`、`V_lt_U`、`U_upper` 和 `U_lt_mul_pred`，当 $b\ge65$ 时，

$$
\frac{4b^2+9(b+1)-16384}{6}\le V(b)<U(b)
\le\frac23 b^2+8b,\qquad U(b)<b(b-1).
$$

令最小路径为 $x_0=b,\ldots,x_h\le64$。每边两种费用差为 $x_i$。用 $2x_{i+1}-x_i\in\{3,4\}$ 得

$$
\Delta=U(b)-V(b)=\sum_{i<h}x_i
=2b-2x_h+\sum_{i<h}(2x_{i+1}-x_i).
$$

故 $\Delta\ge b$ 且 $\Delta=2b+O(\log b)$，因为 $x_{i+1}-4\le(x_i-4)/2$。同一段程序若在成功时已接近 $V$，生成端留给输出和失败重试的空间只有线性量级。

### D3 的程序在哪里超支

沿 [prime_decider](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/OneBitMachines.lean) 回到 [Flow.uniform、larger 和 trial](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Decision.lean)。在素数上，试除必经。记 $a=2b+2$，由 [Grid](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Grid.lean) 得

$$
R=\mathrm{limit}(b)=2b(2a)a^4+6=128b(b+1)^5+6.
$$

1. `trial` 对 `unary_limit a` 减一后调用 `every`。`every → sumRange → descend → down → iterate` 先建立长度 $R-1$ 的 `marks`，再用 `.loop 1` 消耗它。见 [Sums](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Sums.lean)、[Countdown](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Countdown.lean) 和 [Iteration](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Iteration.lean)。
2. [Flow.step](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Flow.lean) 将每次循环判断编为 `.access … (.get …)`，[Many.program](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/Uniform/Stacks.lean) 的 `.act (.get …)` 至少执行一次 `.getA`。只数非空轮次，这些栈读已有 $R-1>b^2$ 步。`skip` 消除不会删掉它们。
3. 这排除了照此逐轮执行的实现。`Flow.uniform` 和 `fixedPairABCD` 通过存在量词交付机器，接口未暴露可直接求值的特定表。上述推导没有在 Lean 中提取该表或证明 `¬TraceBudget`，也不约束换算法后的 D3。

另查共同祖先 `R0221` 之后的 `main` 快照 `R0001`。单模数版 [select_bounds](../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/Bounds.lean) 证明 $r\ge b^2+1$。[trial](../lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/Decision.lean) 仍展开 $r-1$ 轮，单计循环读取就至少 $b^2$ 步。即使选模免费也超支。这份代码未合入本分支。

### Lucas 共享幂的适用范围

对 $m=p-1$，$b\ge65$ 的素数满足 $m\ge2^{b-1}$。从 1 开始，经过 $j$ 次加法最大指数至多 $2^j$，故无论如何共享，包含 $m$ 的链至少需要 $b-1$ 次加法。

如果每步新写满 $b$ 个栈位，单写入就达 $b(b-1)>U>V$。即便把这些结果改为证书字段逐个读入，也违反 `accepted_length_lt`。若共 $k$ 步，令 $w_i$ 只数第 $i$ 步独占的栈操作，其他费用为 $H$（不含两带必读和停机），则必须有

$$
\sum_{i=1}^k w_i+H\le V(b)-b-|c|-4.
$$

故 $k\ge b-1$ 时每步平均至多约 $2b/3+O(1)$ 次独占栈操作。若有 $d$ 个互不重叠的整字弹出再压回过程，光搬运就有 $2bd$ 步。只做窗口化、共享前驱或把哈希查表计为一步均不能解释这笔费用。变长、融合更新或不同判据仍可研究，需另计取数、因子来源及其递归认证、模约化与最大公因数检查。这里没有给一般模乘建立线性下界。

### 建议试验的证书格式与两台机器

考虑一张固定的有限控制表 $K$，使用原机已有的读整数、读选择位、两栈操作和停机指令，不写输出。每个 $n$ 的选择树有限且完整，叶集为 $Z(n)$。一次运行恰好读完叶字 $z$，用 $t(n,z)$ 步（含停机）返回布尔值。要求所有成功叶都推出素性，每个素数至少有一个成功叶，成功叶的 $1\le|z|\le B(b)$ 对所有位数成立。可以要求每条路径先读一位，以排除空的成功证书，读写此位也计费。

- **制证机**每读一位就经一个按位值分支的输出状态写出该位，然后回到 $K$ 的后继。最终输出 $c=z$，失败也照付，故 $g=t+|z|$。输出带的反转恢复原顺序。
- **核验机**用证书带供给选择位，每次遇到提前结束便转拒绝停机。把原停机换成读一次证书末尾再停机，只有恰好结束且原标志为真才接受。完整叶耗时 $t+1$，叶后多出的位只探测一次。若证书在第 $j$ 步请求选择位时耗尽，耗时 $j+1$，任取一条延长叶即可界定。有限完整树保证每个串要么在某叶停止，要么是某叶的真前缀，超预算串也停机。

在上述正确性条件下，对所有充分大的 $b$ 证明下列两式就足够。第二行对每个同位数素数 $p$ 单独使用，$w_z=2^{-|z|}$。

$$
\begin{aligned}
&\forall n,\ \mathrm{size}(n)=b\ \Longrightarrow\ \max_{z\in Z(n)}t(n,z)+1<V(b),\\
&\sum_{z\in Z(p)}w_z(t(p,z)+|z|)<U(b)\sum_{z\in\mathrm{ok}(p)}w_z .
\end{aligned}
$$

第一行覆盖合数和失败叶。在 `ReplayTiming` 条件下，它与 E 等价。第二行若成功质量为 $s$，每条成功叶生成费用至多 $U-d$，失败叶至多 $L$，则 $(1-s)L<sd$ 足够。若成功叶 $t\le V-2$ 且 $|z|\le b$，可取 $d=\Delta+2-b$。例如 $s\ge1/2$ 时，$L<\Delta+2-b$ 足够。若成功和失败都接近 $V$，固定比例失败便无法靠这点余量消化。

**严格边界示例。** 假定 $b=2048$，仅读一个随机位，两个分支一成一败。令成功分支 $t=V-2$，则 $v=g_{\rm ok}=V-1=2\,804\,027$。含重试的成本正好是 $g_{\rm ok}+g_{\rm fail}$，故 $g_{\rm fail}\le4046$。取 4047 即与 $U$ 相等。可用下列命令复核这两个数值，算例不代表已找到这种程序。

```sh
python3 -B tools/bit_race_costs.py 2048 --verify 2804027 --attempt 2808073/2 --success 1/2
python3 -B tools/bit_race_costs.py 2048 --verify 2804027 --attempt 1404037 --success 1/2
```

**对一般候选也适用的筛选。** 由 `prime_of_success`，生成器本身就必须排除合数成功。成功轨迹还必须读到整数末尾，否则在 $p(1+2^b)$ 上沿相同随机字仍能成功。新输入的有限前缀无关叶集质量为 1，必有与该字前缀可比的叶。较短叶会在下一次读随机位时失败，较长叶会带着未读的随机位停机，两者都与叶必须成功返回一个结果矛盾。因此同一随机字必为叶，导致合数成功。故成功叶满足 $g\ge b+|z|+|c|+2$。此外每个素数必有一条成功叶 $g<U$，否则单计成功叶的加权时间就至少是 $sU$。

对上面的复制方案，若所有叶都复制恰好 $r$ 个选择位，失败也至少花 $2r+1$ 步，故必要条件为 $s(U-b-1)>2r+1$。例如只有一个成功字且 $2^r\ge b^2$ 时，$sU\le1$，已违反 `success_mass_floor`。允许合数偶尔通过的测试则直接违反 D。

### 联合决策点

1. **我方负责 E 和核验正确性**。先审计一次成功路径及最慢拒绝路径的逐位读写，再给出证书解析、重放、全域停机与 `VerifierJob`。优先尝试把不同的充分判据作为短选择字的分支，逐支证明接受可靠。
2. **协作方负责 F 和制证正确性**。为同一批分支给出逐素数的成功覆盖、失败费用及输出计时，证明 `GeneratorJob`。分支仅对特殊素数族快、其余素数退回旧程序时，覆盖或费用仍会失败。
3. **双方共同冻结**同一提交下的控制表、入口、位序、叶集和失败语义、两张编译表、`out/ans/g/v` 及 D 的两份证明，汇成 `Plan.lean` 中唯一的 `P : EF.Candidate`。原始判据和成本均过筛后再落定此文件。若选择位可以去掉且全输入都达标，则直接转回 `DecidesPrime` 与 `TraceBudget`。

当前缺口是给出充分判据族，让每个素数都有足够多的廉价成功选择，同时所有选择在合数上快速拒绝。重放只解决证书和程序如何衔接，尚未解决这一算法问题。

## 分支协作

```sh
git fetch origin
lake exe cache get
lake build BitRace.Speed
```

在各自的本地分支开发。共同候选可放入 `BitRace/EF/Plan.lean`，约定同一个名字和提交号。一人新增 `BitRace/EF/VerifyProof.lean`，另一人新增 `BitRace/EF/GenerateProof.lean`。合并时在 `BitRace/Speed.lean` 导入两份证明。新增文件可先用 `lake build BitRace.EF.VerifyProof` 或 `lake build BitRace.EF.GenerateProof` 独立验证。

## 路线一 · 一般证书

[Shared.lean](../BitRace/EF/Shared.lean) 中的 `EF.Candidate` 把一对固定机器和 D 的两项正确性证明放在一起。任何替换都要重新证明这两项。只知道存在某个候选，不足以给出它的具体运行成本。

### E · 最坏核验时间

目标为 `EF.VerifierJob P`，可参照 [Verifier.lean](../BitRace/EF/Verifier.lean)。证明存在起点 $e$，从此每个 $b$ 位自然数 $n$ 和每个长度不超过 `budget b` 的证书串 $c$，都能在某个 $t<V(b)$ 的步数内返回结果。

- 包含合数、错误格式、错误证书和边界长度。D 保证超预算串也停机，从 65 位起，同一位数上的 E 还能推出这些串也在时限内停机。
- $t$ 可以是上界。A 与 D 会把它换成同一台机器的首次停机时间。
- [读写下界](../BitRace/EF/ReadCost.lean)给出硬约束。若接受，则 $v(n,c)\ge b+|c|+3$。任何通过 E 的方案都满足 $|c|\le V(b)-b-4$。静态预算通常大得多。

为什么要读取两条带子的末尾？若没有读到整数结束标记，在其低位优先的二进制串后再接一份自身，得到合数 $n(1+2^b)$，同一次接受仍然成立，违反 D。若没有读到证书结束标记，追加足够多的位就会让超预算证书也被接受。两次读结束标记和一次停机另外收费。

### F · 含失败重试的制证期望

目标为 `EF.GeneratorJob P`，可参照 [Generator.lean](../BitRace/EF/Generator.lean)。证明存在起点 $f$，从此每个 $b$ 位素数 $p$ 都可以给每片随机叶 $z$ 指定停机上界 $T(z)$，满足

$$
\sum_{z\in Z(p)}2^{-|z|}T(z)
< U(b)\sum_{z\in\mathrm{ok}(p)}2^{-|z|}.
$$

- 左边必须计入失败叶。右边只计成功叶。D 保证素数输入的成功概率为正，`generateAt_iff` 已证明该写法与原题等价。
- `generator_io_cost` 给出每片叶的必要步数 $|z|+|\mathrm{out}(p,z)|+1$，这里输出长度只计算写出的证书串。即使失败，这些步骤也要计费。
- `weighted_io_lt` 和 `success_mass_floor` 可先排除不可能的方案。成功概率 $s$ 必须满足 $1<U(b)s$，加权读写成本也必须严格低于 $U(b)s$。两项均为必要条件。

### 合并验收

```lean
import BitRace.Speed
open BitRace

example (P : EF.Candidate) (he : EF.VerifierJob P) (hf : EF.GeneratorJob P) :
    D3.Frozen :=
  EF.frozen_of_jobs he hf

#check EF.frozen_iff_jobs
#check EF.target_of_jobs
```

两人可以各自选择起点，合并自动取 $\max(65,e,f)$。若两人分别证明不同候选上的 E 与 F，这段代码将无法应用。应先冻结控制表、证书格式、随机叶集和两台机器的计时函数。

## 路线二 · 一位证书

[OneBit.lean](../BitRace/EF/OneBit.lean) 复用 D2、D3 的压缩和编译定理。这里两人只需共享同一有限状态类型、程序和入口。正确性一方给出轨迹，成本一方对任意返回标志的停机轨迹计费。

1. `EF.DecidesPrime P q` 要求每个自然数都有一条返回正确素性标志的轨迹。初始整数为 `n.bits`，两栈为空。
2. `EF.TraceBudget P q` 要求充分大位数上，所有输入的停机轨迹都满足 $t-z+2<V(b)$。$t$ 含停机，$z$ 为轨迹中的空跳转数。只可在已证明正确的压缩编译器下扣除 $z$。
3. `EF.traceBudget_of_square` 提供较强的充分条件 $3(t-z+2)\le2b^2$。它使用 B 在 2048 位之后的下界。达不到该条件时仍可直接与精确的 $V(b)$ 比较。

```lean
import BitRace.Speed
open BitRace

example {S : Type} [Fintype S] (P : S → UniformPair.Cmd S) (q : S)
    (hc : EF.DecidesPrime P q) (ht : EF.TraceBudget P q) : D3.Frozen :=
  EF.frozen_of_trace_jobs hc ht
```

这条路线是充分条件。要证明一般证书的完整等价，请用路线一。

## 用数值快速筛选

[计算器](../tools/bit_race_costs.py) 按 $q(b)=\lfloor b/2\rfloor+2$ 递推，降到 64 位或以下停止。每条边的生成费用为 $bq$，核验费用为 $b(q-1)$。它只检验传入的数值，无法代替对全部输入和全部充分大位数的 Lean 证明。

| 位数 | $U(b)$ | $V(b)$ | 可接受串长度上限 | 一位方案的 $t-z$ 上限 |
| ---: | ---: | ---: | ---: | ---: |
| 65 | 2,210 | 2,145 | 2,076 | 2,142 |
| 125 | 8,000 | 7,875 | 7,746 | 7,872 |
| 126 | 10,400 | 10,209 | 10,079 | 10,206 |
| 128 | 10,758 | 10,564 | 10,432 | 10,561 |
| 2,048 | 2,808,074 | 2,804,028 | 2,801,976 | 2,804,025 |

```sh
python3 tools/bit_race_costs.py 65 125 126 128 2048
python3 tools/bit_race_costs.py 65 --verify 2144 --attempt 1105 --success 1/2 --trace 2142
python3 -B -m unittest -v tools.test_bit_race_costs
```

第二行演示严格不等号。单次平均 1,105 步、成功率一半，含重试成本为 2,210 步，恰好等于 $U(65)$，因此 F 在这一位数上不通过。小位数的失败本身不排除更大的起点。

## 分支复验

加入 E 拆分后，`lake build BitRace.Speed` 的 93 项任务通过。`bash tools/bit-race-d3/check.sh --replay` 核查了 46 个竞速模块中的 1,614 个声明和 8 条独立核对定理，公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。全部 46 个模块及 `Audit` 已通过内核重放。手册中的三段 Lean 示例已分别编译通过。

此前费用计算器已用动态规划交叉核对 65 到 512 位的最低费用，另测了 2,048 位和严格不等号边界。E 拆分只改动证明、审计和说明，未重跑这些数值测试。

若要连同独立的 Lucas 共享幂模块和费用计算器一起复验，在仓库根目录使用锁定的 Lean 与 Mathlib 版本运行以下命令。

```sh
lake build
bash tools/bit-race-d3/check.sh --replay
python3 -B -m unittest -v tools.test_bit_race_costs tools.test_lucas_shared_powers
```

审计脚本用冻结原文检查 `frozenJobs` 和 `frozenVerifierCases`。最终交付仍需同一个具体候选上的 E1、E2、E3 和 F，或同一个确定性控制表上的正确性和轨迹上界。
