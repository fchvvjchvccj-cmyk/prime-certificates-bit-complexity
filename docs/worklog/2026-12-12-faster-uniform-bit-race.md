# 逐位双栈素性证书竞速的拆题方案

2026-12-12 · [研究台冻结命题 `L-prime-certificates-faster-uniform-bit-race`](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race)

## 2026-12-12 · E0 交接后的执行计划

**下一步先查大奇合数的最晚拒绝路径，同时核对奇素数的覆盖和失败重试费用。** 详细计划在本地协作仓库 `./` 的 `研究版` 分支 `R0291`，见 `docs/EF.md` 开头。以下三分法和旧路线保留作历史参照。

对照了 `研究版` 提交 `R0078` 的 [E0 交接](../E0-handoff.md)、[F 费用与重放](../Replay.md)、[总装源码](../../BitRace/ReplayRace.lean) 以及本地 `研究版` 的 `R0134`。已看到 `cut_cost`、`primeReject_iff_all` 和 `verifier_iff_all_E23` 的实现。本轮只读核对定理签名和证明，未独立编译、合并两个分支或更改进行中的 E0a 工作树。

1. **E0a、E0c 先交三条路径的费用表。** 从 `prime_iff_packet` 的 $k=2$ 特例开始，在满足门槛的路径上先去掉余类多项式开销。对最迟拒绝的奇合数、成功奇素数及同耗时尾串、奇素数失败选择，分别核算寻找和认证 $q$、递归、底数抽样、两次模幂、最大公因数、栈搬运及停机。标明已证上界、必要成本和未知项。只有可达路径的必要成本在任意大位数上超限才能据此排除实现。
2. **F 同步检查覆盖。** 大素因子分支的 `Sampler.near` 有后端成功和真实计时前提。对缺少合适 $q$ 的素数另列补充判据。两套确定性判据才可直接使用 `TwoTests.Tests` 的一位公式，含内部抽样的分支按完整选择树重算。
3. **E0b 复用重放编译器。** 只需为选定核心给出固定表、入口和完整有限树。优先接 [`OddPlan.frozen`](../../BitRace/Replay/Preparation.lean)，分别证明 `safe`、`small`、`reject`、`profit`。偶数交给现有封装，1 仍要拒绝。首位已经读过时，奇数拒绝界为 $T_n.\mathrm{time}(c)+2<V(b)$，奇素数要求 `Tree.credit (CM.U b) T_p > 1`。不再单独派发 E1，E2 包含给成功串追加尾位的拒绝路径。
4. **合并前核对接口。** 交接版没有本地 `VerifierSplit.lean`，本地判据版缺少 `ReplayRace.lean`。同一候选上先转换接口再云端复验。

## 2026-12-12 · E 的三项最坏时间证明

**重放方案的后续简化。** 协作分支 `研究版` 的提交 `R0014` 新增[由 E2 和 E3 推出 E 的说明](2026-12-12-bit-race-e-replay.md)，并在原对话文档加入入口。满足文中重放条件时，E2 的拒绝路径覆盖 E1 的耗时。预算内版本需处理满长证书，任意长度版本可用超长尾串。新增 Lean 证明由协作者报告完成，本次只上传文档，未独立重放该证明。远端两份文档均已逐字节核对。

**对话文档已分享。远端分支提交与本地一致，GitHub 返回的 7,089 字节文档与本地逐字节一致。

本地协作仓库 `./` 的 `研究版` 分支在 `R0292` 上新增提交 `R0015`。先读该提交的 `docs/EF.md` 和 `BitRace/EF/VerifierSplit.lean`。**已证明拆分等价，具体快速机器及三项时间上界仍缺。** 旧的 `R0220` 不含本次接口。

| 任务 | Lean 目标 | 需要控制的最坏情况 |
| --- | --- | --- |
| E1 | `EF.AcceptedJob P` | 素数上所有接受串，包含制证机未输出的串 |
| E2 | `EF.PrimeRejectJob P` | 素数上的拒绝路径，尤其截断、追加尾串和最后一步失败 |
| E3 | `EF.NonprimeJob P` | 非素数上的任意串，包括迫使核验机走完整条检查路径的串 |

对同一个 `P : EF.Candidate`，每项分别选起点，要求其后的每个 $b$ 位输入在各自范围满足 $v(n,c)<V(b)$。`EF.verifierJob_iff_cases` 证明三者合起来恰好等于 E。`BitRace/Speed.lean` 的 `EF.frozen_iff_verifier_cases` 证明三者再加 `EF.GeneratorJob P` 与冻结原题双向等价。可取共同起点 $\max(65,e_1,e_2,e_3,f)$。

`BitRace/EF/ReadCost.lean` 增加了 `run_append_of_short`。对于 $b\ge65$，E 的整体限时在所有串、预算内串、长度至多 $V(b)-2$ 的串上等价。若在这个长度的前缀上按时停机，就没有步数读到其结束标记，任意后缀也不影响这次运行。短于前缀的串仍需检查。

若沿用随机重放，先筛选可靠且能覆盖每个素数的判据族，同步估算最慢成功和拒绝路径的逐指令费用，再与 F 共定控制表、位序、叶集和错误语义。`leaf_comparable` 已由 D 和 Kraft 不等式推出任意串与某片叶子前缀可比。**须另证 `ReplayTiming P.M t`**，其中完整叶和延长串耗时 $t+1$，真前缀耗时不超过 $t$。随后 `verifierJob_iff_leaf_cases` 允许只对素数成功叶、素数失败叶和非素数全部叶证明 $t+1<V(b)$。选择重放与否不影响通用拆分。此次只做项目内拆题和复验，未启动母题攻关、推送或提交研究台。

### E 拆分的云端复验

独立数据盘目录为 `${WORKDIR}`。复用了下方 EF 基线已校验的云端离线工作副本、Lean 4.36.0 和相同 Mathlib 缓存。仅向新目录上传本次需要的三个 Lean 文件及审计、重放脚本，逐一核对 SHA-256。首次构建中两个证明步骤未能展开匿名函数，显式给出目标类型后重新构建，93 项任务通过。新增模块在关闭隐式变量并把警告当作错误时也编译通过。

`tools/bit-race-d3/audit.py` 新增 `frozenVerifierCases`，直接核对冻结原文。共核查 46 个项目模块、1,614 个声明、8 条独立核对定理，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。这 46 个模块和 `Audit` 均通过内核重放。协作手册三段 Lean 示例分别通过。未重跑与此次拆分无关的费用计算器和 Lucas 数值测试。

以下命令从本轮云端目录执行，先核对现有检查点。最近一份为 `${WORKDIR}/checkpoints/verified.sha256`，对应日志为 `logs/build02.log`、`logs/replay01.log`、`logs/strict.log` 和 `logs/example1.log` 至 `logs/example3.log`。

```sh
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp"
export XDG_CACHE_HOME="$PWD/cache" XDG_STATE_HOME="$PWD/state"
cd work
sha256sum -c ../checkpoints/build.sha256 ../checkpoints/replay.sha256 ../checkpoints/verified.sha256
lake build BitRace.Speed
bash tools/bit-race-d3/check.sh --replay
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true BitRace/EF/VerifierSplit.lean
for i in 1 2 3; do
  lake env lean -DwarningAsError=true "../inputs/example$i.lean"
done
```

## 2026-12-12 · EF 协作路线评估

远端 `main` 实查为 `R0001`，与拆题分支的共同祖先为 `R0221`。ABCD 已整合，C 已完成。下文的 D3 交接和最初拆题思路为历史记录。

按原 `Flow.trial` 的循环构造，试除计数串有 $128b(b+1)^5+5$ 位。单模数版的 `select_bounds` 也令试除至少有 $b^2$ 轮。按这两种实现逐轮读栈就超出核验门槛。这是源码分析，尚未形式化证明某个提取控制表的轨迹下界。建议优先评估可重放选择位的充分判据，制证逐位抄写选择，核验独立重跑并查串尾。共用核心含停机成本为 $t$ 时，完整叶耗费 $g=t+|z|$、$v=t+1$。成功叶必须排除合数，失败叶也收费。还没有找到满足两项限时的程序，未冻结候选或开始联合攻关。

### 云端复验

独立盘目录 `${WORKDIR}`，输入为基线提交的 `BitRace/`、`BitRace.lean`、`lean/`、工具链和 Lake 配置与锁文件，以及费用计算器和测试。归档 `inputs/ef-R0220.tar` 两端 SHA-256 一致。工具链沿用 `${WORKDIR}/rootfs/opt` 下的 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。仅在云端 `work` 副本省去联网依赖段。首次构建因 Lake 重设 `LEAN_PATH` 找不到 Mathlib，随后在 `work/.lake/build/lib/lean` 链接上述缓存，原样重跑通过全部 91 项。核对了源文件未变，重复构建和 4 项费用测试通过。未重跑声明公理审计。

在此目录按下列步骤复核，构建日志为 `logs/offline.log`、`logs/recheck.log`，测试与严格边界算例见 `logs/costs.log`、`logs/margin.log`。先确认 `工作目录` 仍挂载已核实的独立盘。

```sh
sha256sum -c checkpoints/verified.sha256 && sha256sum -c checkpoints/margin.sha256
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp"
export XDG_CACHE_HOME="$PWD/cache" XDG_STATE_HOME="$PWD/state"
cd work
lake build BitRace.Speed
python3 -B -m unittest -v tools.test_bit_race_costs
python3 -B tools/bit_race_costs.py 2048 --verify 2804027 --attempt 2808073/2 --success 1/2
python3 -B tools/bit_race_costs.py 2048 --verify 2804027 --attempt 1404037 --success 1/2
```

后两条只复核假设成本，一成一败等概率时失败叶从 4,046 增至 4,047 步使 F 从通过变为等号失败。

## D3 完成后的协作交接

2026-12-12，D3 会话完成，源码和复验记录分别提交为 `R0252`、`R0293`。下文保留最初拆题时的判断。当前已证明一对固定机器的正确性，严格速度界和 Miller 见证仍需证明。

- 原始导入 R0235 保存 D3 的 32 个 Lean 文件，包括 23 个统一判定机依赖。导入时逐文件核对 SHA-256，并比对 Git 入口对象与辅助目录树。
- 协作版本 R0236 沿用协作者的模型和既有四个 Lean 文件，增加 [Integration.lean](../../BitRace/Integration.lean)。`affordablePath` 给出平方界，`fixedPair` 在同一机器实例上给出正确性与速度条件，`frozen_of_bounds` 接受 C、E、F 的条件。包含六份笔记、适配 Lake 的 D2/D3 核对与重放脚本、依赖接入和 README。
通过 `git ls-remote` 和 GitHub 提交接口确认了 `main`，树为 `R0294`。53 个远端文件的路径、模式和对象 ID 与本地完全一致，其中本次新增或更新 45 个。没有改动主项目远端，也没有提交研究台或创建 PR。

云端独立盘复验目录为 `${WORKDIR}/`，检查点 `checkpoints/final.sha256` 的 SHA-256 为 `原校验值已省略`。在该目录运行 `sha256sum -c checkpoints/final.sha256` 复核。输入清单位于 `checkpoints/release1.sha256`，构建及审计日志为 `logs/final.log`、`logs/d2.log`、`logs/d3.log`。为避免重新下载依赖，仅在云端测试副本中去掉网络依赖声明，使用相同锁定版本的 Mathlib 预编译缓存。原始清单与 Lake 配置保留在 `work/saved/`。在 `work/` 执行 `lake build`、`bash tools/bit-race-d2/check.sh` 和 `bash tools/bit-race-d3/check.sh --replay`。37 个项目模块及独立核对模块均通过内核重放，1,466 个项目声明与 4 条核对定理的公理依赖仅涉及 `propext`、`Classical.choice`、`Quot.sound`。未从零下载依赖复验。

## 最初的拆题思路

**先解决核验的最坏时间。** 即使一份证书能快速生成，核验机也要在同一限时内处理所有合数和预算内的伪造串。题中的两个 CM 比较可以用同一条最便宜的路径处理。制证一旦快过这条路径，Miller 比较也成立。

## 六个子任务

下表的名字供本地分工使用。前四项有下文的数学推导或已有实现可参考。最后两项必须针对**同一对固定程序**证明，仍然开放。

| 编号 | 交付条件 | 依赖 |
|---|---|---|
| A　首次停机 | 从给定步数内成功的 `run` 提取最小步数 $t$ 和相同结果，证明 $t-1$ 步返回 `none` | 独立 |
| B　CM 最小成本 | 构造每个位数的完整路径，证明同时达到生成最小值 $U$ 和核验最小值 $V$ | 独立 |
| C　Miller 见证 | 每个 $b\ge65$ 找到一个 $b$ 位素数 $p$，满足 $\mathrm{miller}(p)\ge b^2$ | 独立，配合 B 消去 Miller 条件 |
| D　程序与正确性 | 固定生成器、独立核验器及证书格式，满足下述全部输入条件。确定性方案可用一位证书 | A |
| E　核验步数 | 每个充分大的 $b$，每个 $b$ 位自然数 $n$ 及每个 $\lvert c\rvert\le B(b)$ 的串均有 $v(n,c)<V(b)$ | B、D |
| F　制证步数 | 每个充分大的 $b$ 和每个 $b$ 位素数 $p$，含失败重试的期望成本 $G(p)<U(b)$ | B、D |

**推进顺序。** A、B、C 可以并行。算法设计先按 E 筛掉过慢的核验方案，选定证书格式后让 D、E、F 使用同一套读写规则。一位方案可以把这三项合成下文的单个判定机条件。

**怎样合并。** 取 $b_0$ 为 65 和 E、F 两个起点的最大值。用 B 将 E、F 的严格比较推广到任意路径。对 C 给出的同一个 $p$，每个 $b$ 位素数 $r$ 都满足

$$
G(r)<U(b)\le b^2\le\mathrm{miller}(p).
$$

反过来，原题对每条路径成立，当然也对 B 构造的路径成立。因此保留 A、D 的语义和正确性要求后，E、F 就是原题的全部速度条件。这里的比较仅针对冻结命题定义的成本。

## B　为什么只用比较一条路径

令 $q(s)=\lfloor s/2\rfloor+2$。当 $s\le64$ 时停下，令 $U(s)=V(s)=0$。否则取下一项 $q=q(s)$，递推

$$
U(s)=s q+U(q),\qquad V(s)=s(q-1)+V(q).
$$

此时 $q<s$，故路径完整。用强归纳证明 $U,V$ 单调不减。跨过 64 时从零变为正数，之后相邻两项的 $q$ 不减，首边成本不减，后缀成本由归纳假设不减。任何合法首步 $s\to j$ 都有 $j\ge q$。对后缀再作归纳，首边、后缀都不会比上述选择便宜。两种计费方式因此共享最优路径。

例如 $128\to66\to35$，生成限额是 $128\cdot66+66\cdot35=10758$，核验限额是 $128\cdot65+66\cdot34=10564$。限额本身不允许取到。这个例子只说明计费方式，原题允许 $b_0>128$。

**量级和常数。** 对 $b\ge65$ 有

$$
4b^2-16384+9(b+1)\ \le\ 6V(b)\ <\ 6U(b)\ \le\ 4b^2+48b .
$$

- 任意合法边满足 $j\ge s/2+3/2$，代入得 $6s(j-1)+4j^2-4s^2\ge9(s+1)$。沿路径求和消去中间平方项，终点至多为 64，右侧只保留第一项即得下界。
- 每条边生成比核验多收 $s$ 步。对生成用强归纳，取 $q\le s/2+2$，有 $3U(s)\le3s q+2q^2+24q\le2s^2+22s+56\le2s^2+24s$。这也给出 $U(b)\le b^2$。

两项都是 $\tfrac23 b^2+O(b)$。从 $b\ge2048$ 起，两项均严格大于 $\tfrac23 b^2$。整机步数不超过 $\tfrac23 b^2$ 是方便的充分条件。贴近边界的候选应直接用递推式，单写 $O(b^2)$ 无法判断常数。

## C　用伯特兰定理避开奇部为 1 的情形

令 $m=2^{b-1}$。要在 $m+1<p<2m$ 内找素数。用 [Mathlib 的伯特兰定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html#Nat.exists_prime_lt_and_le_two_mul) 分两种情况。

- $b$ 为偶数时，$m+1$ 大于 3 且能被 3 整除。对 $m$ 应用定理，所得素数不等于 $m+1$ 或 $2m$。
- $b$ 为奇数时，对 $m+1$ 应用定理。上端的 $2m$、$2m+2$ 均为大于 2 的偶数，$2m+1=2^b+1$ 大于 3 且能被 3 整除，因此所得素数小于 $2m$。

于是 $m<p-1<2m$，$p-1$ 不是二的幂，其奇部 $d\ge3$，所以 `d.size - 1 ≥ 1`。又 $\ln p\ge(b-1)\ln2\ge(b-1)/2$。对 $b\ge65$，$p-2$ 和 $\lfloor2(\ln p)^2\rfloor$ 均至少为 $b+1$。题中的 Miller 乘积至少为 $b\cdot1\cdot b$。不要求每个素数都有这个下界。

## A、D　如何沿用已有双栈机

`L-prime-certificates-upper-uniform-polynomial-pair` 的本地提交 `R0247` 中，`UpperUniformPolynomialPair/Machine.lean` 的 `Code`、`run` 和 `budget` 与本题一致。`Pair.lean` 给出 `generate` 和 `verify`。旧上界只保证给足步数能停机，需补以下接口。

1. 对 `loop` 归纳，证明返回 `some result` 后增加步数仍返回相同结果。用 `Nat.find` 取首次返回任意 `some` 的步数。零步总是 `none`，最小性给出前一步失败，单调性保证输出相同。
2. 对**每个**自然数 $n$，$Z(n)$ 是有限前缀无关集合，权重 $2^{-|z|}$ 之和为 1。每个叶子均恰好耗尽随机位并首次停机。每个素数至少有一个成功叶。所有成功叶输出非空、长度不超过 $B(b)=48b^2+256b+24$、且能通过核验的证书。
3. 核验机在所有 $(n,c)$ 上首次停机，包括超长串。接受必推出 $n$ 为素数且 $1\le |c|\le B(b)$。只有 E 的限时允许排除超长串。

**一条充分路线。** 沿用 `Pair.lean`，取 $Z(n)=\{[]\}$，让固定的确定性判定程序在每个 $n$ 上返回正确素性标志。制证机先写一位 `[false]`，核验机只对恰好这一位的证书重新判素，其他串至多 3 步拒绝。若判定程序首次运行需 $t(n)$ 步（含停机），其中有 $a(n)$ 条 `skip`，按旧编译器每条 `skip` 多花一步，其余指令各一步。制证和正确格式核验分别需 $t+a+1$ 与 $t+a+2$ 步。只要对所有充分大位数的**所有输入**证明

$$
t(n)+a(n)+2<V(b),
$$

E、F 同时完成。这是对新判定程序的设计目标。原题也允许核验比重新判素更便宜的证书方案。

## E、F　先筛掉明显超预算的实现

- **先看读取成本。** 任何接受运行必须读到两个输入的末尾并各读一次空标记。否则可把证书延长到超过 $B(b)$，或把素数 $p$ 换成低 $b$ 位相同的合数 $p(1+2^b)$，而不改变接受轨迹。加上停机，$v(p,c)\ge b+|c|+3$。因此限时生效后，接受串必须满足 $|c|\le V(b)-b-4$。核验机也不能先把预算内最长的伪造串全部读完再拒绝。
- **多项式判定程序。** `研究版` 的 `UniformPairResearch/ReducedAlgorithm.lean` 与 `PrimePowers.lean` 把试除上限缩到 $R'=64b^4+128b^3+80b^2+16b+6$。充分大的 $b$ 位素数有 $\lfloor\sqrt p\rfloor\ge R'$，且不会提前命中因子。按现有循环逐个试除，即便每轮只计一步，$R'-1$ 也已超过 $U(b)$。可复用机器语义和证书封装，需要替换这段算法。
- **[Lucas 共享幂](2026-12-12-lucas-shared-powers.md)。** `L-prime-certificates-upper-lucas-shared-powers` 的 `R0295` 控制已知因子时的加法链长度。若要从指数 1 构出 $p-1>2^{b-2}$，每步最大指数至多翻倍，至少要 $b-1$ 次加法。若每次对应模乘都重新逐位写满 $b$ 位，仅写入就要 $b(b-1)>U(b)$ 步。这个障碍只针对这种写法。改用其他表示时，还须计算因子来源、构链、取数、模运算和失败重试成本。
- **随机方案。** 设 $A(p)=\sum_{z\in Z(p)}2^{-|z|}g(p,z)$，$P(p)$ 是成功叶权重和。对每个素数证明 $P(p)>0$。当 $b\ge b_0$ 时，对每个 $b$ 位素数分别证明 $A(p)<P(p)U(b)$，等价于 $G(p)<U(b)$。分子包含失败叶，不能在不同素数之间平均。

## 核对记录

与公开接口的 `statement` 逐字一致。入口为 `lean/Conjectures/PrimeCertificates/FasterUniformBitRace.lean`，模板仅导入 `Mathlib`，无指定前置。`takes_cuts=false`，`cut_reason=cuts_closed`。

在云端独立数据盘 `${WORKDIR}/` 用 Python 3.12.3 运行下方代码。进入该目录后以 `sha256sum -c checkpoints/SHA256SUMS` 检查输入和日志，以 `python3 -I -B input/check.py` 复核。动态规划逐一枚举合法首步，65 至 4096 位共 4032 个位数全部通过，记录在 `logs/dp.log`。这只检查计费公式。本文推导尚未用 Lean 形式化，也没有构造出达到限时的程序对。

```python
u, v = [0] * 65, [0] * 65
for b in range(65, 4097):
    q = b // 2 + 2
    u.append(min(b * j + u[j] for j in range(q, b)))
    v.append(min(b * (j - 1) + v[j] for j in range(q, b)))
    assert u[b] == b * q + u[q] and v[b] == b * (q - 1) + v[q]
    assert 4*b*b - 16384 + 9*(b+1) <= 6*v[b] < 6*u[b] <= 4*b*b + 48*b
    assert u[b] < b*(b-1) and (b < 2048 or 4*b*b < 6*v[b])
assert (u[128], v[128]) == (10758, 10564)
print("OK", len(u) - 65)
```

## 2026-12-12 单模数优化版协作交接

协作仓库提交 R0001 在 ABCD 和 Lucas 之后加入两个独立入口，GitHub 的 main 提交、树和 51 项文件变更均已核对。研究版取自 R0296，复用位竞速已有的 Uniform 基础模块。固定双栈机版取自 R0107，入口及 26 个辅助模块逐文件与源提交的 Git 对象一致。两版含同名声明，按协作仓库 README 分开导入。固定机器的选模使用有界循环，研究版哈希表的模乘计数不能直接用作 E、F 的位时间界。

在云端独立盘 `${WORKDIR}/pair3` 用锁定的 Lean 4.36.0 与 Mathlib 缓存运行 `lake -f offline.toml build`，165 个任务通过。协作仓库的 `bash tools/uniform_pair/verify_single.sh` 与 `bash tools/uniform_pair/verify_formal_single.sh` 在同一离线配置下通过，分别重放 13 和 27 个模块、核查 40 和 12 项公理依赖。最初按整个前缀重放未成功，现按文件重放，入口用硬链接单独处理。此次未重复运行可选的 `--full` 慢测试。检查点为同级 `../checkpoints/pair3-built.sha256` 和 `../checkpoints/pair3-tests.sha256`，均已复核。云端日志与构建产物未上传。

## 2026-12-12 · 免分解的指数覆盖与 n+1 单判别式

本轮研究有两个结果。第一，任意自然数都可使用不分解前驱、不做多项式模幂的短字判据，但在下述共享幂模型中，任意固定速率的指数覆盖都不可能达标。第二，给 $n+1$ 有大二幂因子的输入一条只需要标量 Lucas 迹和一次开方的路。两条都是数学判据，尚无满足严格时限的统一机器对。这里的改进相对于项目基线，未主张文献优先权。

### 先尝试 n+1 分支

从低位连续的 1 读出 $n+1=Fu,\ F=2^{s+2},\ u$ 为奇数。只在 $u<F^2$ 时启用。先检查正负余类可能给出的因子，再选择 $0\le a<n$。以 $V_0=2,V_1=a,V_{j+1}=aV_j-V_{j-1}$ 定义迹，要求 $V_{(n+1)/4}=0\bmod n$。不需要分解 $u$，也不需要递归认证、gcd、Jacobi 符号或扩环运算。

1. [RacePlusTrace](../../lean/RacePlusTrace.lean) 在每个素因子 $d$ 上取 $v+w=a,vw=1$。由 Frobenius 自同态，$v^d$ 为 $v$ 或 $w$。又因 $V_j=v^j+w^j$，通过时 $v^{(n+1)/2}=-1$。反复对偶数指数除二得 $F\mid d-1$ 或 $F\mid d+1$。这里 $d$ 为奇素数。所用域扩张只出现在证明里。
2. [RacePlusCubic](../../lean/RacePlusCubic.lean) 若 $n$ 合成，互补因子的符号相反，可写 $n=(Fx+1)(Fy-1)$，$x,y>0$。故 $u=Fxy+y-x$。由 $u<F^2$ 和 $x\le xy$ 得 $xy\le F$，所以 $|y-x|<F$。又因 $u$ 奇而 $F$ 偶，$xy$ 必为偶数。于是唯一候选是 $P=2\lfloor(u+F)/(2F)\rfloor$。算 $D=\lfloor\sqrt{(u-FP)^2+4P}\rfloor$，在真分解上它等于 $x+y$。取 $x=\lfloor(D+FP-u)/2\rfloor,\ y=\lfloor(D+u-FP)/2\rfloor$，只有两因子都大于 1 且回乘正确才报命中。在迹通过的前提下，无命中当且仅当素数。27 和 35 在 $F=4$ 时都需要 $P=2$，直接向下、向上取整各会漏一个。$a=0$ 使这两个合数的奇数次迹均为零，故判别式不能删。
3. [RacePlusParameters](../../lean/RacePlusParameters.lean) 对 $p+1=4k$ 的素数，取二次域中阶为 $4k$ 的 $g$。$v_i=g^{2i+1}$，$0\le i<k$。$v_i+v_i^{-1}$ 为 Frobenius 不动点，降回基域。两个迹相等只能来自相等或互逆的根，所取半段排除了重复。$v_i^{2k}=-1$，所以至少 $k$ 个不同参数通过。实际可抽 $b=p.size$ 位并拒绝 $\ge p$ 的值，成功率至少 $(p+1)/(4\cdot 2^b)>1/8$。若已经有整机的逐叶账单，失败重试使期望费用为单轮平均费用除以成功率，至多放大 8 倍。此处没有把全宽均匀参数的结果套给短字扫描器。
4. [RacePlusFast](../../lean/RacePlusFast.lean) 给出可执行检查、可靠性、参数下界和时间障碍。相邻迹用 $V_{2j}=V_j^2-2,\ V_{2j+1}=V_jV_{j+1}-a$。按源码每个奇部二进制层算一平方一乘，二幂尾段由每层一平方一乘降为一平方，省 $s$ 次普通模乘。$151+1=8\cdot19$，$8^2<151<8^3$，而 $151-1$ 的二幂部分只有 2。该例确实扩展了只看前驱二幂或只看后继平方门槛的覆盖。$p\equiv 1\bmod4$ 没有这条分支，例如 13。

**最迟拒绝与实际步数。** 设 $N$ 为已有蒙哥马利帧列数，固定块宽 $K>0$，$2^{KN}\ge4n$。单动作已有时钟 $A=(20K+8)N^2+(20K+12)N+6$，且 $KA\ge20b^2$。在逐平方调用这一控制器且不提前退出的路径上，仅尾段就需 $sA$。由 $b\le3(s+2)$，当 $b\ge65$ 且 $3K+120\le20b$ 时即超过 $U$ 和 $V$。这是 cubic_clock 的必要费用。可达合数族为 $F=2^{4j+5},n=3F-1$。它有 $4j+7$ 位且被 5 整除，$P=0$，开方回乘不命中，任意合法参数都会进入没有额外前筛的完整尾段。late_clock 对 $j\ge15,K\le20(4j+3)$ 给出任意重放后继的超限。试除 5 可剪掉这族，未排除带此筛的新实现。这条实现要继续推进，需要降低连续平方的位搬运成本。

### 免完整分解的通用判据与共享下界

[RaceQuotientCover](../../research/uniform/lean/RaceQuotientCover.lean) 设每个可能的最小素因子 $d$ 满足 $F\mid d-1$。无条件取 $F=1$，或者用 E0a 的 ExactOrder 证明此条件。令 $T=\lfloor(\lfloor\sqrt n\rfloor-1)/F\rfloor$。对 $1\le a<n$ 检查

$$
\gcd\left(n,\ a\prod_{T/2<i\le T}(a^{Fi}-1)\right)=1.
$$

只需 $\lceil T/2\rceil$ 个差项。每个 $1\le k\le T$ 都整除区间内的 $\lfloor T/k\rfloor k$。合数若未被初始底数拦下，取 $k=(d-1)/F$，费马小定理迫使至少一项在模 $d$ 下为零。反向对素数可用原根。程序使用 Binary.compute 和逐次模约化的 accumulate。省掉初始底数会误收 $(n,a,F)=(9,3,1)$，信任未认证的 $F$ 会误收 $(9,2,3)$。直接按 $Fj+1$ 试除也是可比较的慢基线，指数覆盖的价值在于分析共享能力，未证明它快于试除。

[RaceCoverRate](../../research/uniform/lean/RaceCoverRate.lean) 对 $b\ge2^{24}$ 的每个素数，抽 $w=1+\lfloor3b/8\rfloor$ 位，$a=1+\mathrm{val}(z)$。失败时必有 $\mathrm{ord}_p(a)\le\sqrt p$，即使正参数 $F$ 随字变化也成立。按阶分组，对最大组的两两整数乘积应用 E0a 的 Tuples 和 DivisorBound。令 $D(v)=4\cdot2^{16}+\lceil v/16\rceil$，坏字集 $B$ 满足

$$
|B|^2\le 2^{2D(b)+D(2w+2)+\lceil b/2\rceil},\qquad 8b|B|\le 2^w.
$$

小输入穷举底数，不需证书包含原根。reduce 已消掉覆盖和小输入见证义务，仍需一个实现 choose 的固定 Backend 和 E2、E3 的 Deadline。与 E0a 在 2048 位起的同宽保证相比，这里的充分起点更大，换来免分解。不要把小输入穷举当作可取的工程方案。

[RaceCoverBarrier](../../research/uniform/lean/RaceCoverBarrier.lean) 从指数 0、1 起任意共享平方和乘法。$c$ 个加法门至多产生 $c+2$ 个指数，均不超过 $2^c$。允许免费做所有两两差，若每个 $1\le k\le T$ 都整除某个正差，则正差积被 $\mathrm{lcm}(1,\ldots,T)$ 整除。对 $T\ge7$，由 Mathlib 的 Chebyshev.two_pow_le_lcmUpto 得

$$
  2^T \le \mathrm{lcm}(1,\ldots,T) \le \prod_{\delta>0}\delta
  \le 2^{c(c+2)^2}.
$$

差按不同值取一次。故所需 $T\le c(c+2)^2$，与链选择、哈希表和分桶调度无关。若逐门使用上述控制器，$c\le\lfloor(K-1)/20\rfloor$ 是通过预算的必要条件。更一般地，若一条真实路径已证明 $c\le R\,W$，$W$ 为后端真实步数，则 missed_deadline 对 $F=1,b\ge\max(512,2R)$ 和任意 $a_0\le b^2$ 证明完整字的生成、验证及加一位的非法串都超过相应预算加 $a_0$。这里 $T>(b^3+2)^3$，而未超限将推出 $c\le b^3$。该假设须由具体实现证明，不能仅凭抽象乘法个数断言它。直接按 band 逐项计算的版本在所有大输入的合法底数上都执行，first_band 甚至只需第一段已有模幂时钟。任意大素数和奇合数均可达。若只覆盖实际可能的阶、用多底数代数约束或隐式计算结果式，整段覆盖前提须重审。

### 与现有模块共用的账单

令 $W$ 包括到停机前的参数转换、位长与商、取整开方、回乘、认证及递归、模幂运算带、模乘、约化、一次合并 gcd、分支、比较、两栈搬运和清理。通用 $F=1$ 时找因子、递归和认证为零。新后继分支不做 gcd，读连续 1、核对奇部和立方门槛、选择参数及恢复栈序仍须收费。下表是已证明的短字重放外层和必要费用，未构造完整后端，不能填出未知的 $W$ 上界。

| 路径 | WordScan 的真实外层时钟 | 约束 |
|---|---|---|
| 合数最迟拒绝 | $2b+2w+4+\max_z W(n,z)$ | E3 要求每个输入的最坏字达标，慢兜底也占时 |
| 素数验证成功 | $2b+2w+4+W(p,z)$ | 每个接受字都须严格低于限额 |
| 制证与失败重试 | $G=(2b+3w+3+\mathbb E W)/\Pr[\mathrm{成功}]$ | 统一短字时放大至多 $8b/(8b-1)$，最慢失败也进分子 |
| 非法串 | 完整字加尾位的拒绝费用与完整字完全相同，截断由完整叶支配 | E2 不可省去拒绝路径。Backend.probe 和 deadline_iff 已处理静态长度预算 |

E0a 接 fromOrder 或直接取 1。E3 可将 hit 用作确定性前筛，只有命中时才凭分解拒绝整数，迹失败只拒绝这次尝试。F 可接 coverage 或 reduce。后继分支需独立的全宽装载器和实际叶树，若混合两个分支，按实际质量重新计入全部失败叶。已有 Lucas 自适应树在提供完整认证表后有 $2\lfloor\log_2(n-1)\rfloor(\mathrm{size}(h)+1)$ 模乘上界，$h$ 为含重数表长。新分桶可降低个别链费用，但不能移除上述整段覆盖下界。单模数研究版有 $O(b^{7/2})$ 同余项上界，新两支的多项式同余项均为零。以上算术量只用于比较结构。

### 文献对照与未排除方向

- [Voloch 的 AKS 改进](https://emis.muni.cz/journals/JTNB/2004-1/Voloch.pdf) 利用倒数与变量替换扩充平移集。给定无小因子和单射条件，可把 $B$ 个检查扩至约 $2B$ 个平移。选模应同时计入筛到 $B^2$、阶条件、扩环维度 $r$、实际平移数、共享表查找和写回。若某实现对一条素数路径至少物化一次 $r$ 个 $b$ 位系数，光压栈便需 $rb$ 步。只有证明可达及该布局才可据此筛除。没有排除稀疏或隐式表示。
- [BLS 原文](https://scispace.com/pdf/new-primality-criteria-and-factorizations-of-2-1-2qx5k7wzb4.pdf) 和 [Morrison 的 Lucas 检验](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1975_v029_n129/2005474.pdf) 给出部分分解的参照。前驱 Pocklington 路线可复用 E0a、E3。这里补上后继符号相反时的单候选恢复，未把正负两侧的任意认证因子合并。
- [Berrizbeitia 第 3、4 节](https://arxiv.org/pdf/math/0211334) 的前驱分支用 $2^{\max(s-k,0)}$ 个平移和维度 $2^s$，其中论文的 $s=\lceil2\log_2\log_2 n\rceil$、$k=v_2(n-1)$。后继分支需另核对参数条件。本轮的纯迹后继分支只在立方门槛内代替扩环检查。
- [Bernstein 随机制证](https://cr.yp.to/primetests/quartic-20060914-ams.pdf) 把找证和核验分成近二次和近四次。随机找到扩环参数、证明环条件和排除真幂都要计费。论文的上界无法用来证明失败，也未给出逐位速度证书。下一步值得检验不依赖整段指数差覆盖的证据，以及连续迹平方能否跨轮共享表示。

### 云端复核

主仓接手时为 R0297，期间另有 Lucas 提交 R0298。本轮 Lean 源码由本段所在研究提交固定，可用 `git log -1 -- lean/RacePlusCubic.lean` 定位。协作依赖为 R0087 的短字线。CLI 在云端 bit-race-cm-b-20261212 工作目录使用独立包执行 prepare L-prime-certificates-faster-uniform-bit-race --problem prime-certificates，logs/live 与已校验的冻结声明一致。

使用云端现有 Lean 4.36.0 和 Mathlib。协作目录有并行构建，复制依赖后从已核验的 e0a-slim.tar 恢复并重编聚合入口 BitRace/EF/Criterion.lean，固定在 deps。该依赖不随主项目自动构建。上传以下八个源文件后在本轮云端目录复验。检查点仅存云端，复跑可跳过清单中已逐个验证的模块。

```sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in RaceQuotientCover RaceCoverRate RaceCoverBarrier RacePlusTrace RacePlusCubic RacePlusParameters RacePlusFast RaceResearchAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../finalbuild/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
```

[独立核对入口](../../research/uniform/lean/RaceResearchAudit.lean) 列出 18 项定理的公理依赖，仅有 propext、Classical.choice、Quot.sound。有限回归覆盖 0 到 600 的小输入、0 到 100 的区间长度，以及 4 个二幂指数与 20 个奇部的组合，逐个枚举全部参数。151 的 38 个成功参数通过检查。以上有限回归没有测量冻结机的运行时间。八个模块均已严格重编及内核重放通过，源码、产物、日志共 32 项哈希检查通过。正式日志在 `logs/*.strict` 和 `logs/*.kernel`。初次编译遇到命名空间、归约、弃用语法和并发更新依赖问题，修正后使用独立构建目录复验。

## 2026-12-12 · 从二进制前缀确定 Lucas 参数，核算读入和长零串

本轮完成了一个确定性判定算法的正确性证明、两个真实双栈控制器和一份有条件的重放接口。冻结命题仍待证明。令 $b=\mathrm{size}(n)$，$e=v_2(n+1)$，$F=2^e$，$u=(n+1)/F$。小于四位的输入查小表。其余输入中，$b\le 3e$ 时必有 $e\ge2$ 且 $u<F^2$，反之在 $e\ge2$ 时亦成立。边界等号由 $u$ 为奇数排除。该分支仅需二幂分解，不用递归认证奇部。其余输入回到 E0a 的 Single.decidePrime，仍可能需要大量多项式同余。Route.all_iff 在全部自然数上证明了混合算法的正确性。

### 选参及正确性

记 $\chi$ 为分母为 $n$ 的雅可比符号。先拒绝模 24 余 15 的输入，再按上轮的 hit 核对唯一候选分解。未命中时取 $a=4t-2$，目标是在素数上同时满足 $\chi(t)=-1,\chi(t-1)=1$。

1. 模 8 余 3 取 $t=2$。模 24 余 7 取 $t=3$，二次互反律给出 $\chi(3)=-1,\chi(2)=1$。两类均不调用雅可比子程序。
2. 余下为模 24 余 23。设素数 $p=n$，$x_j=\lfloor(p-1)/2^j\rfloor$。从 $x_0=p-1$ 到最后非零前缀 1，符号从负变正。中间各项都非零且小于 $p$。每次二分保留左负右正的区间，允许符号多次变化。最终得到相邻的 $t=x_j$ 和 $\lfloor t/2\rfloor$。由于 $\chi(2)=1$，前者不可能为偶数，故 $\chi(t-1)=1$。在合数上即使中间得到零也按固定规则缩短区间，安全性对参数无要求。
3. 在代数闭包取 $r^2=t,q^2=t-1$。令 $v=r+q,w=r-q$，则 $vw=1$，且 Frobenius 给出 $v^p=-w$，于是 $v^{p+1}=-1$。由 $v^2+w^2=a$，参数为 $a$ 的 Lucas 迹在下标 $(p+1)/4$ 为零。平方根只出现在证明里。程序从相邻迹求出奇部的迹，随后做 $e-2$ 次平方减二。若合数通过零迹测试，上轮 forces 和 criterion 强制其被 hit 命中，矛盾。
4. Prefix.pick_cost 给出每次至多 $\mathrm{size}(b)$ 个询问。Prefix.correct 用减法、互反和二分约简实现符号，每次初始燃料 $4b+2$，势函数 $2(\mathrm{size}(a)+\mathrm{size}(d))+(a\bmod2)$，$d$ 为当前分母。代码不调用素因子表。燃料只约束算术递归深度。

上轮每个适用素数在 $p$ 个参数中已证明至少有 $(p+1)/4$ 个成功值。若独立均匀抽取，平均尝试数至多为 $4p/(p+1)$，另有抽样代价。本轮恰做一次迹判定，省去所有失败尝试。例如 151 原有 38 个成功值，直接取 $t=3,a=10$。先前的前缀二分在该例用了 3 次询问，现为 0 次。两版的不等式均未将询问数或模乘数代入冻结时钟。

### 双栈接口与逐路径账目

Route.run 证明了从输入低位开始的真实 Runs。固定整数 $K\ge2$，低位连续 1 每位给计数器加 2，遇到第一个 0 起每位减 1。余数放有限控制，商放 B 栈。下溢转去仅拷贝，结束时排空标记，A 栈留下完整反序输入。读写各 $b$ 步，每个标记各压弹一次，另有输入结束和一次空弹。分流精确费用为 $2b+2\lfloor2e/K\rfloor+2$。例如 $K=16$ 时至多 $9b/4+2$，对二次项系数贡献为零。

令 $W(n)$ 为从分流出口至停机前的真实工作步数，$T=2b+2\lfloor2e/K\rfloor+W(n)+5$。Route.Backend 要求同一个有限表在所有输入上给出这一段的 Runs。该表仍待实现。它须支付从 A 重新定位奇部、模 24 分类、hit 的整数开方与回乘、选参的索引与约简、迹运算、换向和清理。走单模数分支还须计入选模、互素性与阶检查、试除及同余等全部实际工作。后继纯迹分支不另求 GCD 或认证奇部。重放在入口取一位，两种值走同一张表。

| 路径 | 精确费用或待证条件 |
|---|---|
| 素数成功验证及制证 | 两个一位串均成功，验证和制证各 $T$，包含取位、验证末尾或生成写位以及停机 |
| 失败重试 | 素数成功质量为 1，失败质量为 0，总期望为 $T$ |
| 合数最迟拒绝 | 所有非空串都拒绝，费用 $T$。每个位长需控制所有合数上的最大值，不能只计命中前筛的路径 |
| 非法证书 | 空串 2 步。任意非空追加串与完整串同为 $T$，在末尾拒绝 |
| 严格门槛 | Backend.verify 和 generate 分别给出 $T<V(b)$、$T<U(b)$。Backend.frozen 还要求实际后端和充分大时逐输入的前一个不等式 |

E0a 可接 Route.all_iff，E3 可用 composite15、hit 和确定性拒绝，F 可复用 Backend.plan、valid、mass 与重放编译器。单模数回退的 Single.one_row 在 $b\ge65,r>\mathrm{limit}(b)$ 且真实费用至少 $b\min(r,\mathrm{shifts}(b,r))$ 时已超 $U$。现有 Lucas 共享幂可用于多指数工作，本轮尾段只有一条依次依赖的平方链。

### 两组可达合数与必要费用

**旧二分流程。** Strip.supply 取大奇素数 $r$，令 $2m+1=r^2$，$n=2^{2m+1}-1$。因 $2^r-1\mid n$ 故合成，任一素因子 $d$ 下 2 的阶是 $r$ 或 $r^2$，故 $d>r$。不做模 24 分流或指数检查时，第一次交换产生 $2^{m+1}(2^m-1)$。若每除二一次都把中间分子完整写回再读，前 $m$ 个中间值的独立读写位置至少占 $3m^2+m$ 步，$m\ge64$ 时超过两项预算。Strip.bypass 证明新分流直接取 $t=3$，此下界不再适用于新流程的这组输入。

**当前分流。** 对任意固定试除上限 $L$，取
\[
 w=\prod_{i=0}^{L+1}(2i+1),\quad u=w^2,\quad
 k=L+200+100\,\mathrm{size}(u),\quad e=2(k+\mathrm{size}(u)),\quad n=2^e u-1.
\]
$n+1$ 是平方，故 $n$ 有差平方分解。每个不大于 $L$ 的素数整除 $n+1$，从而都不整除 $n$。Strip.supply23 证明 $n\bmod24=23$，走后继分支，且 $u<2^e$ 令 hit 未命中。对首次中点 $j=\lfloor(\mathrm{size}(n-1)-1)/2\rfloor$ 有 $k\le j\le e-k$，分子 $a=2^{e-j}u-1$ 为奇数且 $1<a<n$。交换后的差为
\[
 n-a=2^{e-j}u(2^j-1).
\]

- Hard.lower 收取前 $k-1$ 个中间分子的完整读写。若能提供 Written 指定的互不重叠指令位置，费用至少 $3(k-1)^2+k-1$。由 $100b\le203(k-1)$，仅这一段的二次系数下界 $30000/41209$ 就高于 $2/3$。定理直接用 $3U(b)\le2b^2+24b$ 处理线性项，证明两项预算均被超过。
- Hard.fast 与 Strip.run 给出六状态控制器。若差已经低位朝上放在 A 栈，分母模 8 的翻号标志已在控制中，弹出 $e-j$ 个零并读回、恢复首个 1，恰用 $e-j+2$ 步，保留两栈底部及未读输入。Strip.jacobi 核对符号。此处没有重复读写其余位，不能套用 Written。取得差值、对齐和其余雅可比步骤仍须计费。
- Hard.tailCost 另证本族按所选参数做完整尾段时最终迹非零。设原蒙哥马利控制器块宽为 $K'>0$、列数 $N$，$4n\le(2^{K'})^N$，$3K'+120\le20b$。若实付至少 $(e-2)\,\mathrm{Mont.action}(K',N)$，则 $V(b)<U(b)<t$。即使雅可比部分完全免费，逐轮调用该控制器仍不成立。该结论允许任意固定小素数表，但未涵盖预先检查 $n+1$ 是否为平方、提前终止、压缩表示或跨轮共享的其他控制器。

### 云端复验和续算位置

本轮接手主仓 R0299，沿用 R0300 的后继判据与云端 race-mixed-1212/finalbuild，E0a 单模数依赖 R0301 的独立副本放在 deps。本轮源码提交可由 git log -1 -- lean/RacePrefixAudit.lean 定位。源码在本地维护，以下为云端目录内的复核命令，依赖前述两组外部模块。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in RacePrefixSign RaceBinaryJacobi RacePrefixSearch RacePrefixShortcut RaceRouteMachine RaceRouteClock RaceRouteDecision RaceRouteReplay RaceJacobiStrip RaceJacobiFamily RaceJacobiCost RaceJacobiHard RaceJacobiHardCost RacePrefixAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../finalbuild/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译和内核重放全部通过。最后检查点 ${WORKDIR}/checkpoints/strict.sha256 覆盖 14 个模块的源码、olean、logs/*.strict 和 logs/*.kernel 共 56 项。核对入口 RacePrefixAudit 列出 28 项定理的依赖，仅见 propext、Classical.choice、Quot.sound。有限交叉检查覆盖 1 至 79 的奇分母及其从 0 到分母的分子、4096 以下模 4 余 3 的素数选参、512 以下小表及后继分支和 8、9、13、17、21、25 六个回退样例。有限检查不代替运行时间证明。

## 2026-12-12 · 双向二幂判据与可调乘积窗口

**阶段结果。** [RaceBoth](../../lean/RaceBoth.lean) 的 Band.both_iff 对全部自然数证明判定等价于素性。Band.same 与上一轮的混合算法逐输入等价。此次算法执行时不再回退到 Single.decidePrime，不用完整因子分解、递归认证或多项式同余。导入旧模块是为了复用证明与重放接口。成本瓶颈转移到小系数试除、乘积候选、非剩余搜索和连续模平方。直接枚举的版本已证明会超时。

### 分解与证明

小输入直接判定，偶数大于 2 即拒绝。对奇数 $n>2$，取 $k=\lfloor(n+1)/4\rfloor$，将 $k$ 写为 $2^s u$，其中 $u$ 为奇数。设 $e=s+2,F=2^e$。模 4 余 3 时 $n+1=Fu$，余 1 时 $n-1=Fu$。两支统一选用满足 $u<(FH)^2$ 的正整数 $H$，故范围放宽至 $n\pm1<F^3H^2$。实际 span 取 $2^{\lceil\max(0,\mathrm{size}(u)-2e)/2\rceil}$。

- **后继支。** 复用前缀选参与零迹判据。若合数通过，最小素因子必在 $\pm1\bmod F$ 中，搭配余因子可写成 $(Fx+1)(Fy-1)$，其中 $x,y>0$。设 $P=xy$，则 $u=FP+y-x$，奇偶性迫使 $P$ 为偶数。先试除 $Fi\pm1$，$1\le i<H$，只接受真因子。余下 $x,y\ge H$。若 $x\ge y+FH$，则 $u=(Fy-1)x+y\ge(FH-1)(H+FH)+H\ge(FH)^2$。反向偏差同样矛盾。因此 $|x-y|<FH$，从 $\lfloor(u+FH)/(2F)\rfloor$ 向下取 $H$ 项必含 $P/2$。用 $(u-FP)^2+4P=(x+y)^2$ 恢复，最后回乘。Band.single 证明 $H=1$ 时筛法与旧 hit 完全一致。
- **前驱支。** 以二进制雅可比找符号 $-1$ 的底数，检验 $a^{(n-1)/2}=-1\bmod n$。素数由非平方元存在性与 Euler 判据保证成功。通过时每个素因子 $d$ 下底数非零，且 $F\mid d-1$。若合成，则 $n=(Fx+1)(Fy+1)$，$u=FP+x+y$，$P$ 仍为偶数。先试除 $Fi+1$。若 $x,y\ge H$，由 $P<FH^2$ 和 $H(x+y)\le2P$ 得 $x+y<2FH$。故从 $\lfloor u/(2F)\rfloor$ 向下取 $H$ 项足够。用 $(u-FP)^2-4P=(x-y)^2$ 恢复并回乘。自然数截断或非精确开方不会使素数被拒绝，每个命中都显式检查非平凡分解。底数搜索使用有限上限 $n$，未证明次线性查询界。
- **开方前筛。** [RaceBandFilter](../../lean/RaceBandFilter.lean) 枚举三个模 3 余数的有限组合，证明真因子对不会被过滤。对于 $3\nmid n$，后继支在 $n\bmod3=1$ 时仅保留 $P\bmod3=0$，余 2 时保留 0、2。前驱支在余 2 时仅保留 0，余 1 时保留 0、1。后继 $H=1$ 保留旧实现。过滤在正的连续偶数候选中每三项可省一或两次开方，不能据此声称整机提速相同比例。

| 路径 | 小系数试除上限 | 乘积候选上限 | 未被筛掉时 |
|---|---:|---:|---|
| 上轮后继支 | 0 | 1 | 一次 Lucas 迹，范围外用单模数回退 |
| 本轮后继支 | $2(H-1)$ | $H$ | 至多 $\mathrm{size}(b)$ 次符号查询及一次 Lucas 迹 |
| 本轮前驱支 | $H-1$ | $H$ | 搜索非剩余及一次整数半指数模幂 |

以上只是算术项数。比如 193 与 65537 在前驱支均只需 $H=1$，1031 在后继支取 $H=2$，307 取 $H=4$。强制去掉范围条件却保留 $H=1$ 会错收 $3827=43\cdot89$ 和 $3277=29\cdot113$。二者实际均取 $H=8$，前者由后继窗口回乘拒绝，后者由前驱小系数 $i=7$ 拒绝。反例针对越界使用，旧算法有范围保护。

### 机器费用与下界

[RaceBandResidue](../../lean/RaceBandResidue.lean) 在已有分流出口把高位朝上的 A 逐位转到 B，有限控制按 $r\gets(2r+d)\bmod24$ 更新。每位一弹一压，最后空弹，Runs 精确为 $2b+1$。Residue.backend 将该转移和新判定接入原重放接口。该接口保留旧扫描器，其布尔标记可忽略，扫描费用仍计入。设 $e_+=v_2(n+1)$，$K\ge2$ 固定，$W$ 是从 B 和模 24 状态起到停机前的剩余真实步数。完整非空路径的精确表达式为
\[
 T(n)=4b+2\lfloor2e_+/K\rfloor+6+W(n).
\]
合数最迟拒绝需控制同位长所有合数的 $T$。素数的一位证书制证和验证各为 $T$，重试费用为零。任意多余后缀也用 $T$ 拒绝，空串 2 步。此为给出完整后端 Runs 后的条件结论。$W$ 仍含拆分、试除与取余、循环下标、乘积余数、平方根及回乘、符号运算、模乘约化、栈序恢复和清理。两支均未另设 GCD 或因子认证。E0a 可接 both_iff，E3 可接两侧因子筛，F 可经 adapt 复用 Backend.mass 和 Backend.frozen。

[RaceBandClock](../../lean/RaceBandClock.lean) 的 late 用算术级数素数定理取任意大的 $p\equiv3\pmod8$，此时 $F=4$，$b\ge64$ 时 $H>b^2$。素数无真因子且不会被模 24 余 15 的前筛截断，必到达未命中的小系数筛。若每个小系数至少有一个独占指令位置，overLimit 只收 $H-1$ 步就超过 $U,V$。即使免去全部开方、底数搜索和 Lucas 费用也无法挽救逐项实现。该下界不涵盖批量排除或跳过整段系数。下一步优先研究如何在不枚举这些系数的情况下，证明正负余类中不存在真因子。另需解决固定宽度逐平方的旧下界。

### 云端复核

本轮主仓起点 R0302，源码提交可用 git log -1 -- lean/RaceBoth.lean 定位。依赖 R0062、R0300 和 R0301 的既有云端目录。先核对挂载 UUID、checkpoints/start 及上轮 56 项摘要。固定 Lean 4.36.0，上传九个源文件到 lean 后按以下顺序复核。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in RaceBandFilter RaceBand RaceBandSieve RaceMinusBand RaceMinusRoot RaceBoth RaceBandClock RaceBandResidue RaceBandAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../finalbuild/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

严格编译和内核重放 9 项均通过。最后检查点 ${WORKDIR}/checkpoints/strict.sha256 覆盖源码、olean、logs/*.strict 及 logs/*.kernel 共 36 项。[RaceBandAudit](../../lean/RaceBandAudit.lean) 检查 19 项声明，依赖限于 propext、Classical.choice、Quot.sound。逐项核对 0 至 4095 的素性，另核对 0 至 511 的余数及上述两例。有限回归未测冻结整机步数。

## 2026-12-13 · 一次短指数检验同时认证二幂和三幂

**结论。** [RaceLiftSelect](../../lean/RaceLiftSelect.lean) 的 Lift.all 证明对任意固定上限 $B$ 和任意自然数 $n$，decideLift B n 等价于素性。它复用上轮两侧的候选窗口和选参方法，在强条件成立时批量排除系数。固定奇素数表加逐项试除仍有可达的超时素数族。尚无满足冻结时限的算术后端。

### 判据与证明

奇数 $n>2$ 取 $k=\lfloor(n+1)/4\rfloor$，$j=\max\{i\le B:3^i\mid k\}$。若 $j=0$ 沿用 Band.both。否则设 $e=s+2$，$F=2^e$，$D=3^j$，$M=FD$。模 4 余 3 时写 $n+1=Mw$，余 1 时写 $n-1=Mw$，其中 $w$ 为奇数。允许 $3\mid w$，故只要取到部分三幂就可使用。前驱底数与后继迹参数均同上轮。

| 路径 | 本轮计算一次的值 | 弱条件，保留模数 $F$ | 强条件，提升到 $M$ |
|---|---|---|---|
| 后继 | $t=V_{(n+1)/12}(a)$ | $t=0$ | $t^2=3$ |
| 前驱 | $z=a^{(n-1)/6}$ | $z=-1$ | $z^2+1=z$ |

等式在模 $n$ 的基环上检验。先测弱条件，未命中再做一次平方及比较，两者都不满足就拒绝。两种下标恰为上轮的三分之一，不再另算完整指数。这不等于位时间缩短三分之二。若选入三幂，本版先测根再筛候选，部分原本能被小系数试除提前拒绝的合数可能付出更多费用。

1. 对素数，旧后继条件和三倍迹恒等式给出 $t(t^2-3)=0$，旧前驱条件给出 $z^3+1=(z+1)(z^2-z+1)=0$。域中至少一个分支成立。程序不会在合数环里从零乘积推断某一项为零。若不同素因子分别命中不同根而两条全局等式均不成立，可以拒绝。
2. [RaceSix](../../lean/RaceSix.lean) 给出共同的阶引理。对任一素因子 $d$，因 $3\mid n\pm1$ 且 $n$ 奇，特征避开 2、3。在前驱取 $x=a$，在后继取二次方程 $X^2-aX+1=0$ 的一个根 $x$。令 $z=x^{(n\pm1)/6}$，后继由 $(x^i+x^{-i})^2=3$ 推出 $(x^{2i})^2+1=x^{2i}$。强条件统一为 $z^2+1=z$，从而 $z^3=-1$ 且 $z^2$ 是非平凡三次单位根。任何 $x^l=1$ 中的 $l$ 同时被 $F$ 和 $D$ 整除。二幂沿用 dyadic，三幂从 $3\mid l$ 开始，将 $x$ 替换为 $x^3$ 并把 $l$ 除以 3 归纳。两者互素，得到 $M\mid l$。
3. [RaceLiftForce](../../lean/RaceLiftForce.lean) 证明前驱 $M\mid d-1$，后继由 Frobenius 固定或交换两根得到 $M\mid d-1$ 或 $M\mid d+1$。弱条件只推出原二幂限制。两种情况都可接 [RaceLiftGrid](../../lean/RaceLiftGrid.lean) 的一般偶模数判据，命中须核对真因子或回乘。
4. 弱条件下擅自放大模数会误收 $527=17\cdot31$ 与 $3277=29\cdot113$。前者即使两边窗口长度同为 1，改变模数也会漏掉原余类。两例均写入独立回归。

### 窗口与真实机器成本

[RaceLiftGain](../../lean/RaceLiftGain.lean) 证明 $H'$ 是满足 $w<(MH')^2$ 的最小二幂，求值用 $\mathrm{span}(e,\lfloor w/D^2\rfloor)$。原宽度 $H$ 以 $Dw<(FH)^2$ 确定。强条件将门槛提高 $D^3=27^j$ 倍。由 $16^j\le27^j$，严格得到
\[
 H'=1\quad\text{或}\quad 4^jH'\le H.
\]
这是候选数的比较，强条件是否命中必须逐输入检验。固定 $B=8$ 的云端回归如下。

| 输入 | 支路 | $j$ | 实际选择 | 旧宽度 | 新宽度 |
|---:|---|---:|---|---:|---:|
| 1619 | 后继 | 4 | 强 | 8 | 1 |
| 1621 | 前驱 | 4 | 强 | 8 | 1 |
| 2917 | 前驱 | 6 | 弱 | 8 | 8 |
| 8747 | 后继 | 7 | 强 | 16 | 1 |

按低位在先的输入顺序，前两位同时为 1 时初始进位为 1，其余为 0。对后续位 $d$ 令有限状态 $r\gets(r+d)(3^B+1)/2\bmod3^B$。因 2 在每个模 $3^i$ 下可逆，剩余高位整数为 $m$ 时，$r+m$ 的截断三进赋值保持不变。Read.head 证明结束时与所需 $j$ 一致。有限控制只需一个模 $3^B$ 的余数和头部状态，$B$ 必须固定，不能随输入增长。

Read.run 每位一读一压，末尾一次读空，共 $2b+1$ 步。出口 A 为反序输入、B 栈空，入口状态给出 $j$。与上轮 $4b+2\lfloor2e_+/K\rfloor+3$ 的扫描和换栈相比，此处未输出模 24、二幂分流标志或低位在上的 B 栈。若后端需要这些信息，须重新证明或付费。两版后端费用不可视为相同。

[RaceLiftReplay](../../lean/RaceLiftReplay.lean) 给出 Core.frozen 条件归约。给定真实后端 Runs，非空总时间为 $T(n)=2b+W(n)+4$，含取位、写位或检测末尾、停机。合数所有非空串及素数的非法追加串均在 $T$ 拒绝，空串为 2 步。素数的一位制证和成功验证均为 $T$，成功质量为 1，失败重试为 0。仍须为 $W$ 支付二幂提取、除三幂和确定宽度、取模、换栈、选参、半指数或短指数链、强条件平方、筛查、开方、回乘及清理。提升本身无需额外 GCD 或递归认证。未把抽象算术量等同于双栈费用。

### 不可由固定小因子表解决的情形

[RaceLiftBarrier](../../lean/RaceLiftBarrier.lean) 的 barrier 对每个固定奇数 $m$ 和任意下限，给出更大的素数 $p\equiv3\bmod8$，且 $p+1$ 与 $m$ 互素，任意 $B$ 下都选得 $j=0$。用中国剩余定理同时取 $p\equiv1\bmod 3m$，再用算术级数素数定理。此时 $p+1=4u$，宽度 $H>b^2$，小系数筛和乘积窗都未命中。若逐项实现能给出 $H-1$ 个不同指令位置，则已超过 $U,V$。可把任意固定奇素数表的乘积代入 $m$。下界只约束依靠 $p+1$ 这些因子提升且仍遍历小系数的流程，不约束动态取因子、改用另一侧或隐式排除的实现。

E0a 可复用任意偶模数的 plusSound、minusSound 和两条阶引理。E3 可用两条件都不成立的整数拒绝，适用前提包括本算法已证明的选参，不能把任意抽样底数的失败当作整数合成。F 可复用 Core 的精确一位树。尚未合并协作分支中的带标记短字、缩放和低阶前筛。下一步可直接针对 $p\equiv1\bmod3m$ 研究跨侧证据，或通过非枚举方式证明给定余类仅含平凡因子。

### 云端复核与续算

本轮主仓起点 R0064，研究提交用 git log -1 -- lean/RaceLiftSelect.lean 定位。依赖上轮和前述协作缓存。下列命令从本轮目录运行，先上传本地源码到 lean。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in RaceSix RaceLiftGates RaceLiftForce RaceLiftGrid RaceLiftTest RaceLiftSelect RaceLiftResidue RaceLiftTag RaceLiftMachine RaceLiftReplay RaceLiftGain RaceLiftBarrier RaceLiftAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../finalbuild/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译和内核重放各 13 项通过。最后检查点 ${WORKDIR}/checkpoints/strict.sha256 核对源码、olean、严格日志和重放日志共 52 项。[RaceLiftAudit](../../lean/RaceLiftAudit.lean) 列出 21 项公理依赖，仅见 propext、Classical.choice、Quot.sound。对 $B=0,1,4,8$ 和 $0\le n<4096$ 交叉检查判定及读入余数状态。样例不是整机测速。

## 2026-12-13 · 第五轮，联合使用前驱和后继同余

本轮以第四轮 Lift.decideLift 为基线。新判定 [Cross.all](../../lean/RaceCrossDecision.lean) 对任意固定上限 $B$ 及所有自然数证明了 test B n = true 当且仅当 $n$ 为素数。新分支只处理 $n\equiv3\bmod4$ 且 $j=\max\{i\le B:3^i\mid n-1\}>0$，其余仍用第四轮的 Lift.route。新分支无需完整分解、递归因子证书或扩环多项式模幂。逐项实现仍过不了严格预算，见下方两类可达输入。

### 两侧证据如何缩小搜索

记 $n+1=Fu$，$F=2^{s+2}$，$u$ 为奇数。先将数学判据和获取证据的算法分开。

1. [Cross.criterion](../../lean/RaceCrossCriterion.lean) 只要求 $F\ge4$ 为偶数，$G$ 为与 $F$ 互素的奇数，$n,u$ 为奇数，且每个素因子模 $G$ 余 1、模 $F$ 余 $\pm1$。若为合数，取最小素因子与余因子。模 $F$ 的符号相反，交换后有 $n=(Fx+1)(Fy-1)$，其中 $x,y>0$，$u+x=Fxy+y$。模 $G$ 的正号由乘法归纳传给所有因子，所以 $G\mid x$ 且 $y\equiv u\bmod G$。又 $x,y$ 奇偶相反，故 $2G\mid P=xy$。
2. 取旧宽 $H_0=\mathrm{span}(s+2,u)$，令 $H=\lceil H_0/G\rceil$，则 $u<(FGH)^2$。[Cross.caught](../../lean/RaceCrossGrid.lean) 先试 $x=G,2G,\ldots,(H-1)G$ 及 $y=u\bmod G+Gi$，$0\le i<H$。剩余情形 $x,y\ge GH$。由旧 narrow 得 $|x-y|<FGH$，故真积必在
   $$P_i=2G\left(\left\lfloor\frac{u+FGH}{2FG}\right\rfloor-i\right),\qquad 0\le i<H.$$
   实现中的减法截到零。对保留项取 $\lfloor\sqrt{(u-FP)^2+4P}\rfloor$，真分解给出 $x+y$。复原因子后检查两者均大于 1 且乘积恰等于 $n$，防止非平方、截断或舍入产生误拒。
3. [Cross.root_prime 与 force](../../lean/RaceCrossRoot.lean) 在 $j\ge2$ 时计算 $z=\epsilon 2^{(n-1)/6}\bmod n$，其中 $n\bmod8=3$ 时 $\epsilon=-1$，否则为 1。素数时 Euler 判据给 $z^3=1$，必有 $z=1$ 或 $z^2+z+1=0$。两者皆非直接拒绝。后一条件成立时，每个素因子 $d$ 都不等于 2 或 3，模 $d$ 下 $z^2=2^{(n-1)/3}$ 恰有三阶。由 Lift.ternary 得 $3^j\mid d-1$，可用 $G=3^j$。不要求 $j$ 达到完整三进赋值，也无需逐因子 GCD。
4. [Cross.choose_iff](../../lean/RaceCrossChoice.lean) 对强根另算 $v=(n-1)/(2G)$ 及 $C=\mathrm{span}(1,\lfloor v/G^2\rfloor)$。若 $C\le H$，所有素因子模 $2G$ 余 1，且 $v<(2GC)^2$，直接用 Minus.sieve，只试 $C-1$ 个小系数和 $C$ 个积，无需 Lucas。否则走联合筛，筛未命中且 $s>0$ 时用原来的共享 Lucas 迹验证后继证据。$s=0$ 时所有奇素因子模 4 必余正负一，four 允许整段省去。比较宽度是选路规则，尚无整机最优性证明。

### 只有一层三因子或命中弱根

[Cross.Free.basic_iff](../../lean/RaceCrossMirror.lean) 利用 $n\equiv1\bmod3$，分解的两个因子模 3 同为 1 或同为 $-1$。又 $3\nmid F$，故 $3\mid xy$。若 $3\mid x$ 则 $y\equiv u\bmod3$，若 $3\mid y$ 则 $x\equiv-u\bmod3$。两组小系数都保留，共用步长 6 的一个积窗口。此时取 $H=\lceil H_0/3\rceil$。$j=1$ 直接走这里，连前驱模幂也省去。$j\ge2$ 且 $z=1$ 时已付过前驱模幂，仍走双符号筛。两者在 $F=4$ 时都可省 Lucas。

错误捷径的反例为 $15976747=4273\cdot3739$。该数模 72 余 19，$B=8$ 时 $j=2$ 且 $z=1$，两因子模 9 分别余 7、4。若擅自令 $G=9$ 并走强根选择，bad 错误接受。正式版本拒绝。这个反例及下表各分支的参数均在 [RaceCrossAudit](../../lean/RaceCrossAudit.lean) 回归检查。

### 定量对照和双栈时钟

下表为素数全程走完时的候选个数。小系数列统计 proper 调用位置，含边界守卫。积列先列出枚举数，再单列通过 keep 的 probe 数。计数基线使用第四轮在这些输入实际回退的 Band.plus。旧小系数为 $2(H_0-1)$，联合筛为 $2H-1$，双符号为 $4H-2$。旧版已经使用了模 3 过滤，不能把积枚举数的降幅套到开方次数上。

| $n$ | $B=8$ 分支 | 小系数旧→新 | 积枚举旧→新 | probe 旧→新 | 新增或省去的主运算 |
|---|---|---:|---:|---:|---|
| 4483 | 强根，$G=27,C=H=1$ | 30→0 | 16→1 | 5→1 | 前驱六分之一幂及平方，省 Lucas |
| 8839 | 强根，$G=9,C=2,H=1$ | 14→1 | 8→1 | 3→1 | 加前驱六分之一幂及平方，保留 Lucas |
| 101203 | $j=1,F=4$，双符号 | 126→86 | 64→22 | 21→22 | 无前驱模幂，省 Lucas |

[Cross.Read.tags](../../lean/RaceCrossTag.lean) 对固定 $B$ 取 $M=8\cdot3^B$。从 $(r,w)=(0,1)$ 开始，每位 $a$ 同步更新为 $(r+wa,2w)\bmod M$，得到 $n\bmod M$。有限表可同时给出低三位、所需的前驱深度和 $\lfloor(n+1)/4\rfloor$ 的三进深度。前驱深度在 $n\bmod4\ne3$ 时置零。代价是 [Read.PC](../../lean/RaceCrossMachine.lean) 的控制状态有 $1+3M^2$ 个，不能随输入放大 $B$。Read.run 对读入及复制证明精确 $2b+1$ 步，与第四轮相同，输出 A 栈为反序输入，B 栈为空。

[Core.frozen](../../lean/RaceCrossReplay.lean) 仍需真实有限后端及其 Runs 证明。设后端工作为 $W(n)$，则完整一位树所需 $T=2b+W(n)+4$，包含选择或读取证书位、末尾处理及停机。严格条件为所有充分大输入 $T<V(b)$，对素数制证要求 $T<U(b)$。由先前的 $6U(b)\le4b^2+48b$，后端必要条件为 $W(n)<\frac23 b^2+6b-4$，尚需直接满足更紧的 $V$。

- 合数任意非空证书在 $T$ 拒绝。提前命中筛时只付实际前缀，未命中时可能还要计算最后一条迹或走旧分支。尚无全局最迟拒绝上界。
- 素数两种一位串均成功，验证与制证各为 $T$，成功质量 1，失败重试费用为零。
- 空证书 2 步拒绝，任意非空追加尾串按 $T$ 拒绝，包括成功串加尾。
- 前端之外的 $W$ 须支付二幂拆分、除法、取宽、参数选择、表外算术、模乘与约减、试除、判别式开方、回乘、栈搬运及清理。若走旧分支还须计其雅可比搜索等费用。没有把上述候选数量、云端运行时间或未接入的模乘界算成逐位时间。

### 两类可达输入的必要成本

[Cross.actual、barrier 和 lateComposite](../../lean/RaceCrossBarrier.lean) 固定任意与 72 互素的 $m$，可取任意有限个不小于 5 的素数的乘积。对每个 $B\ge1$，$n\equiv43\bmod72$ 强制 $F=4,j=1$，直接执行双符号筛。记 $H=\lceil\mathrm{span}(2,(n+1)/4)/3\rceil$。由 $n+1=4u$ 及 $u<(12H)^2$，当 $b>64$ 时 $1152 b^4<2^b\le2n$ 给出 $H>b^2$。

- 取任意大的素数 $p\equiv43\bmod72$ 且 $p\equiv2\bmod m$，由中国剩余定理和狄利克雷定理存在。两侧 $p\pm1$ 都与 $m$ 互素，整段筛查无命中。
- 再取素数 $q>16p+16$，$q\equiv1\bmod72m$。合数 $n=pq$ 保持上述同余和两侧互素性。第一段全部 $H-1$ 个候选 $d=12(i+1)+1$ 都小于 $q$，因为 $3(H-1)<H_0$，$H_0^2\le u$ 且 $4H_0<q$。若 $d\mid n$，只能是 $p$，但 $p\bmod12=7$。故第一段全部落空，两素因子均可超过任意给定上限。
- 对为这 $H-1$ 项各付至少一个独立执行步的实现，Fin (H-1) 到 Fin t 的单射给出 $t\ge H-1\ge b^2>U(b)\ge V(b)$。这是对逐项执行的必要成本，覆盖素数成功和合数拒绝。没有排除整体处理、提前改道、动态取因子或不同证书。合数上的 $U$ 仅作数值比较，冻结命题只对素数要求制证。

E0a 可直接复用 criterion、four、force、Free.sound。E3 可用两种根条件均失败时的拒绝、真实因子筛和 lateComposite 压测逐项路径。F 可用 Core 的一位重放费用公式。未改协作分支，未完成算术后端。下一轮重点应放在免逐项的整段排除，尤其是上述两族共同的第一段。

### 云端复核与续算

研究起点 R0108，依赖上一轮固定的协作缓存，提交可用 git log -1 -- lean/RaceCrossDecision.lean 定位。已核对上一轮严格摘要，云端 prepare 的 logs/live 与其冻结命题相同。下列命令从本轮目录执行，输入为本地上传的 lean 子目录内容。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in RaceCrossGrid RaceCrossCriterion RaceCrossRoot RaceCrossChoice RaceCrossMirror RaceCrossDecision RaceCrossTag RaceCrossMachine RaceCrossReplay RaceCrossBarrier RaceCrossAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../verified/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译及内核重放各 11 项通过。${WORKDIR}/checkpoints/strict.sha256 核对源码、olean、严格日志和内核日志共 44 项。25 项公理检查只见 propext、Classical.choice、Quot.sound。$B=0,1,2,8$ 且 $0\le n<4096$ 的判定及余数状态均通过交叉检查。

## 2026-12-13 · 第六轮，整段互素检查和通用重放栈高下界

第五轮留下的困难是小系数筛要逐个判断整除。本轮给出一个可执行的整体排除判据，配合一棵首一多项式余数树。它不需要分解 $n\pm1$，无需模幂链、Lucas 或递归制证。[Batch.all](../../lean/RaceBatchTest.lean) 证明所有自然数上的素性等价。[Profile.cost](../../lean/RaceBatchProfile.lean) 则直接从重放机器指令推导出任意确定性或随机候选都可使用的必要成本。整机严格时限尚未完成。

### 平方差覆盖和防止误拒

给定 $D\ge2$，只需待排除的小素因子模 $D$ 余 $\pm1$。取 $k=2^e$ 和 $L=2Dk^2$。对 $0\le i,j<k$ 及 $r\in\{1,D-1\}$，令
$$c_j=D(k+2kj),\quad a_{i,r}=Di+r,\quad
P(X)=\prod_{i,r}(X-a_{i,r}^2),\qquad A=\prod_j P(c_j^2)\bmod n.$$
$D=2$ 时两种偏移按重数计算。每个因子分裂为 $(c_j-a_{i,r})(c_j+a_{i,r})$，这两项都在 $[1,L)$。反过来，写 $d=Da+r<L$，取 $a=2kj+t$，$0\le t<2k$。若 $t<k$，取 $i=k-1-t$ 和偏移 $D-r$，用中心减去偏移。若 $t\ge k$，取 $i=t-k$ 和偏移 $r$，用中心加上偏移。因此这两类整数没有遗漏。

[cover、exclude、criterion](../../lean/RaceBatchCover.lean) 证明在 $L\le n<L^2$ 且任意素因子满足上述同余时，$\gcd(A,n)=1$ 当且仅当 $n$ 为素数。素数不可能整除覆盖中的任一正项。合数的最小素因子至多为 $\sqrt n<L$，必使积不是单位。单独排除指定余类中的因子可只用 exclude，不必已知全体素因子的余类。两个边界均有实际反例。

- $n=13,D=6,k=2$ 的过长填充碰到 13，错误拒绝素数。正式入口取 $k=1$。
- $n=143,D=6,k=2$ 有 $\gcd(A,n)=143$，也必须拒绝。$169$ 则得到真因子 13。仅在最大公因数严格小于 $n$ 时拒绝会漏判。

入口对 $n<12$ 用有限小表，再拒绝被 2 或 3 整除的输入。其余取 $D=6$，$e=\lfloor(b-4)/4\rfloor$，$b$ 为位长。window 证明 $12k^2\le n<(12k^2)^2$。此处窗口大小由位长决定，数学上只用一次互素测试。right 还允许直接接入第五轮 RightRule，按实际 $D$ 重新满足两侧界。没有把这种选择当成所有分支的最优费用。

### 可执行实现和对照

[系数列](../../lean/RaceBatchPoly.lean) 用低次在先的列表 $m$ 表示首一式 $X^{|m|}-\mathrm{value}(m)$。[约减](../../lean/RaceBatchReduce.lean) 每次移入一个系数，用该等式消去溢出项，余数宽度不超过除式次数。[平衡树](../../lean/RaceBatchTree.lean) 先生成求值点的首一乘积，按左右子树分别取余，最终将叶子处的值相乘。[单位判据](../../lean/RaceBatchUnit.lean) 通过乘积为单位的充要条件传到每项。整个过程允许零因子、重复根和中心在模 $n$ 下碰撞，无需插值除法。没有逐个试除 $4k^2$ 项，也没有生成扩环多项式模幂。

[exactBill](../../lean/RaceBatchBill.lean) 证明当前逐系数计数模型的等式。每个平方算一次环乘法，乘以 $-1$ 计为取负，朴素卷积按输入长度乘积计，约减包括前导零的乘法，叶处保留 Horner 末次乘零。两棵树各需 $\binom{2k}{2}$ 和 $\binom{k}{2}$，偏移及中心平方 $3k$，下降、叶求值及合并 $k(2k+1)+k^2-1$，总共 $(11k^2+5k-2)/2$ 次环乘法。该式没有换算成真实执行步数。

| 输入 | 第五轮小系数 / 开方候选 | 第六轮两棵树叶数 | 第六轮环乘 | 一次 GCD 结果 |
|---|---:|---:|---:|---:|
| 4483 | 0 / 1 | 8 + 4 | 97 | 1 |
| 8839 | 1 / 1 | 8 + 4 | 97 | 1 |
| 101203 | 86 / 22 | 16 + 8 | 371 | 1 |
| 15976747 | 弱根退回双符号 | 64 + 32 | 5711 | 15976747 |

旧强根路线还需前驱模幂，部分需 Lucas。新树消除了这两项和判别式开方，但朴素卷积和约减仍有二次于 $k$ 的开销。没有依据这张表断言整机加速。保留第五轮有利的短窗口供选择。

### 通用逐指令下界和制证重试

[RaceBatchProfile](../../lean/RaceBatchProfile.lean) 中的 scan 直接解释 Replay.Cmd，按实际命令、输入、两栈和选择串行进。令 $H$ 为总栈高峰值，$J$ 为终止时总栈高，$R$ 为输入读取次数（含读空），$C$ 为已消费选择位数。缺位查询按终止步计。对从空栈启动的任意 Replay.Plan、任意输入和任意选择串 $z$，包括截断及追加串，记
$$Q=H+(H-J)+R+C+1.$$
plan 和 charged 证明 $Q\le T.\mathrm{time}(z)$。每条压栈、取栈指令至多使总高度变化一，读入和选择不能同时改变栈高。达到峰值后只为实际下降量收费。后缀不一定被读取。该结论无需把环乘、算术门或候选个数换成执行步数。

- 核验时另付一步，若 $T.\mathrm{time}(z)+1<V(b)$，则 $3(Q+1)<2b^2+24b$。若还要求停机时栈空，clean 给出 $3H+3<b^2+12b$。不清栈的实现可用含 $J$ 的原式。
- retries 对所有完整叶给出 $\sum_z 2^{-|z|}(Q_z+|z|)<U(b)\,\mathrm{mass}(T)$ 这一必要条件。左边同时计入成功和失败尝试，右边只乘成功质量。可直接用于有重试的 F 方案。
- [Batch.both](../../lean/RaceBatchBarrier.lean) 在第五轮两族上证明任意大的素数和双大因子合数均会进入本轮的完整检查。取 $n\equiv43\bmod72$，$b\ge132$，则 $k>b^2$。若一个后端为每个求值点各付独占步骤，Core.missed 给出超时。即便不逐点执行，[Memory.missed](../../lean/RaceBatchMemory.lean) 仍证明从输入已复制到 A 栈的入口开始，只要某时刻两栈总高度达到 $k$，就已超过两项预算。证明使用实际后端 Runs 及初始栈长 $b$，适用于每个系数至少占一位且完整存放 $k$ 项的布局。合数仅需核验预算。两种下界均未排除不展开整树、整段用其他等式表示或提前改道的方案。

### 一位机器接口和适用范围

[Gate.readout](../../lean/RaceBatchGate.lean) 和 [Gate.fast](../../lean/RaceBatchMachine.lean) 用模 24 的仿射扫描同时保留余数和末权值。末权值模 8 非零恰为 $n<4$，可直接处理 0、1、2、3。其余被 2 或 3 整除的输入在读空后立即进入拒绝状态，无需算术后端。每位一读一压，再读空一次，前端恰为 $2b+1$ 步。[Core](../../lean/RaceBatchReplay.lean) 的一位树给出如下时间。

- 非空证书在表内直接处理的总费用为 $2b+4$。其余输入为 $2b+W(n)+4$，包括最晚合数拒绝、素数成功验证和追加尾串拒绝。空证书两步拒绝。
- 素数制证成功质量 1，失败重试为零，完整费用与一位成功验证相同。上面的通用重试下界还能用于其他树。
- 未交付剩余输入的有限状态算术后端。$W$ 仍须包含小表、位长和参数、求中心与偏移、树构建、模乘、加减和约减、清理、GCD、所有寻址与栈搬运。Core.frozen 是带精确运行和限时前提的归约。

E0a 可复用 exclude、criterion、right 处理有证据约束的正负余类。E3 可复用 Gate.fast、Memory.missed、Profile.charged 和 clean。F 可复用 Profile.retries。下一轮应优先避免同时展开 $k$ 个叶或逐个访问它们，单独加快底层多项式乘法仍无法消除这两项必要成本。

### 云端复核与续算

本轮从本地主仓 R0109 开始，提交可用 git log -1 -- lean/RaceBatchProfile.lean 定位。云端 prepare 的 logs/live 与上轮相同。以下命令在本轮目录使用已上传的 lean 子目录。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in RaceBatchPoly RaceBatchReduce RaceBatchTree RaceBatchUnit RaceBatchCover RaceBatchTest RaceBatchBill RaceBatchBarrier RaceBatchGate RaceBatchMachine RaceBatchReplay RaceBatchMemory RaceBatchProfile RaceBatchAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../verified/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译及内核重放各 14 项通过。最后检查点 ${WORKDIR}/checkpoints/strict.sha256 核对源码、olean、严格日志及重放日志共 56 项。[RaceBatchAudit](../../lean/RaceBatchAudit.lean) 中 33 项公理依赖只见 propext、Classical.choice、Quot.sound。对 $0\le n<8192$ 核对判定与表内分流，对 $100000\le n<100768$ 和四个表列样例核对判定。

## 2026-12-13 · 第七轮，两侧同余合并后的欧几里得筛

本轮得到一种无需展开第六轮余数树的分支。[Lenstra 的 Divisors in Residue Classes](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984b/art.pdf) 研究模数超过立方根时求指定余类因子。本轮针对余 1 类独立推导两种提升值的检查，给出 Lean 可执行版本，接入第五轮两侧阶证据。没有主张一般余类因子算法的首创性。

### 判据与证明

设 $n+1=Fu$，$F\ge4$，$G>0$，$\gcd(F,G)=1$，$n$ 为奇数。继承 Cross.LeftRule 和 Cross.RightRule，即素因子模 $G$ 余 1、模 $F$ 余正负一。若为合数，取最小素因子与余因子，交换后写为 $n=AB$，$A,B>1$，$F\mid A-1$。左侧同余由乘法传给所有因子，所以 $L=FG\mid A-1$。当 $n<L^3$ 时，以下方法足以检查是否有这样的分解。也可由其他证据直接提供余 1 因子存在性，见 [criterion、joint、minus](../../lean/RaceStripCriterion.lean)。

1. [相邻行](../../lean/RaceStripLadder.lean) 从 $(s,r,a,q,\epsilon)=(L,n\bmod L,0,1,+1)$ 开始。置 $d=\lfloor s/r\rfloor$，更新为 $(r,s\bmod r,q,a+dq,-\epsilon)$。每步保持 $sq+ra=L$、$r\equiv\epsilon qn\bmod L$、$s\equiv-\epsilon an\bmod L$。检查零余数行后停机。正余数步有 $2(s\bmod r)\le s$，故相邻余数的乘积每步至少减半。[run](../../lean/RaceStripScan.lean) 最多访问 $2\,\mathrm{size}(L)+1$ 行。
2. 令 $M=L^2$。初始 $sA\ge M$，最后 $rA=0$。首次 $U=rA<M$ 时上一项仍有 $sA\ge M$。于是 $V=qB$ 满足 $MV\le sAqB=sqn\le Ln<M^2$。两者均小于 $M$，无需枚举 $A,B$。
3. 因 $A\equiv1\bmod L$，故 $B\equiv n\bmod L$。差 $(rA+\epsilon qB)-(r+\epsilon qn)=(A-1)(r-\epsilon qB)$ 被 $L^2$ 整除。[liftForm](../../lean/RaceStripRow.lean) 因此只需提升 $z=(r+\epsilon qn)\bmod M$。正号时 $U+V$、负号时 $U+M-V$ 均落在 $[0,2M)$，只试 $z,z+M$。
4. [probe](../../lean/RaceStripProbe.lean) 用 $UV=rqn$。正号已知和，开方求差。负号已知差的绝对值，开方求和。先检查非负性和模 64、63、65、11、17、19 的平方剩余，再开整数平方根并回平方。零余数行直接还原 $V$，省去开方。最终仅凭实际真因子拒绝，素数对任意 $L$ 均不会误拒。平方剩余表目前用有限范围搜索表示，须为实际余数提取和判定付费。

### 选路、前置拒绝与实测计数

沿用第五轮记号 $F=2^{s+2},G=3^j$。仅当 $j\ge2$、$n<L^3$、$2(2\,\mathrm{size}(L)+1)<H<C$ 时，把原联合筛替换成新筛。$H$ 为原联合窗口，$C$ 为只用前驱的宽度。[Log.fewer](../../lean/RaceStripLog.lean) 证明新分支的开方次数严格小于旧窗口宽度。对这些强根样例，旧积均为三的倍数，原 keep 会放行。第五轮宽度按相同 $j$ 计算，不能拿较低固定上限的结果替代。

[Strip.decideAll](../../lean/RaceStripEarly.lean) 把筛放在前驱模幂和后继 Lucas 之前，命中即凭真因子拒绝。没有命中还要验证两侧证据。强根进入后继条件，弱根仍走旧双符号筛，别的根直接拒绝。因此弱根或失败根路径可能增加开销。另保留[先求根的版本](../../lean/RaceStripDecision.lean)。[binary_eq](../../lean/RaceStripChoice.lean) 证明了二进制模幂替换。动态入口使用位长作为三进深度上限，计算在后端完成，有限控制不随输入改变。两个版本对所有自然数均已证明与素性等价。

| 样例位长 | $s+2,j$ | 旧联合窗口 $H$ | 新筛访问行 | 实际开方 |
|---:|---:|---:|---:|---:|
| 63 | 8,8 | 160 | 10 | 0 |
| 84 | 12,10 | 285 | 14 | 0 |
| 107 | 15,13 | 1,347 | 22 | 1 |
| 143 | 22,16 | 12,772 | 26 | 1 |
| 186 | 30,20 | 80,727 | 33 | 1 |
| 278 | 45,30 | 22,936,231 | 50 | 5 |
| 371 | 60,40 | 6,516,725,007 | 61 | 3 |

七个样例都命中强根并通过新判定。另有 63、143、371 位合数各在第一行开方一次找到真因子，前置版本没有执行模幂和 Lucas。上表为云端执行新判定和按公式求旧宽度的结果，未跑完旧版的巨大循环。审计列表仅为计数而生成。没有把这些数字当作逐位时间加速比。

三个必须保留的边界由 [RaceStripAudit](../../lean/RaceStripAudit.lean) 固定。去掉立方界，$145=5\cdot29$ 两素因子都模 4 余 1，但筛无命中。漏掉零余数行，$215=43\cdot5$ 在 $L=6$ 时漏判。只试一次提升，$493=17\cdot29$ 在 $L=8$ 时漏判。

### 双栈成本与可达障碍

[adapt](../../lean/RaceStripReplay.lean) 复用第六轮的表内分流和重放接口。非空证书在 $n<4$ 或被 2、3 整除时为 $2b+4$ 步，其余为 $T=2b+W(n)+4$。素数一位验证和生成均为 $T$，成功质量 1，失败重试为零。合数非空串及素数追加尾串按同一输入的完整时间拒绝，空串两步拒绝。$W$ 仍需实际 Runs，含动态赋值、参数和宽度选择、各行欧几里得除法、系数及余数更新、判别式、平方剩余、开方回乘、试除、强根模幂及平方、Lucas 选参与迹、所有栈操作、回退和清理。新筛本身无需递归因子认证或额外 GCD。没有证明所有路径的严格上界。

- $n\equiv43\bmod72$ 时仍选一层三因子，unchanged 和 missed 将第五轮两类可达输入的逐项成本下界传递到本轮。不能据此排除其他后端。
- [Bill.family](../../lean/RaceStripBill.lean) 直接导入本轮复编的 [LucasSweep](../../lean/LucasSweep.lean)。固定任意块宽 $K>0$，存在任意大的素数 $p\equiv19\bmod216$。此时 $j=2,F=4,L=36$，位长至少 18 时不会选新筛，也不会表内返回。二进制前驱幂指数 $(p-1)/6$ 即使免费处理最高位，仍有 $S\ge b-4$ 次平方。若按三轨排程逐次执行这些平方，$b\le KN$，则在 $18b\ge K+288$ 时已证明
  $$V(b)\le U(b)<S((12K+8)N^2+4N+1).$$
  该式使用三轨段自身的真实费用，免费忽略所有乘二、组帧、转换、其他运算及前端时间。不能把本结论推广至非逐平方实现或不同的算术表示。

E0a 可直接使用 joint 和 minus，或用其他阶证据提供 Divisor。E3 可使用 skip 和 clear 将拒绝提前到长模幂之前。F 可复用 adapt 及第六轮重试下界。下一步需要同时研究小 $L$ 下的证据来源和不逐次进行全宽平方的核验方式。

### 云端复核与续算

本轮起点 R0022。额外依赖 R0024 的 LucasSweep.lean，与云端第九轮源码核对后重编。提交由 git log -1 -- lean/RaceStripBill.lean 定位。以下命令从该目录运行。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in LucasSweep RaceStripProbe RaceStripRow RaceStripLadder RaceStripScan RaceStripCriterion RaceStripChoice RaceStripDecision RaceStripEarly RaceStripLog RaceStripReplay RaceStripBill RaceStripAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../verified/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译和内核重放各 13 项通过，含 12 个新模块和 1 个已有依赖。最后检查点 ${WORKDIR}/checkpoints/strict.sha256 共 52 项。35 项公理检查仅见 propext、Classical.choice、Quot.sound。另运行 $0\le n<4096$ 的交叉检查、十个大样例及三个边界反例。有限样例为 Lean 执行检查，全域正确性由一般定理保证。

## 2026-12-13 · 第八轮，共用参数的双投影阶证书与逐素数成功率

本轮把两个问题分开。旧快速入口在同位长整数中的占比有指数衰减上界。新的阶证书对每个大素数都有常数成功概率，但存放完整碰撞表的实现必定超时。未完成冻结命题。

### 第七轮入口的计数

[RaceDuoDensity](../../lean/RaceDuoDensity.lean) 允许任选 $j,e$，只要求 $3^j\mid n-1,\ 2^e\mid n+1,\ n<(2^e3^j)^3$。对 $b\ge2$，令 $t=\lfloor(b-1)/3\rfloor$。满足这些条件的 $b$ 位整数至多 $b2^{b-t}$ 个。因此同位长整数中的占比至多 $2b/2^t$，与底数、寻找参数的算法无关。证明给每个数选一组见证，必有 $j<b$。固定 $j$ 的两数之差被 $3^j$ 和较小的二幂整除，间距超过 $2^t$。用 $(j,\lfloor n/2^t\rfloor)$ 注入即可。这个计数也约束符合条件的素数个数，若要算素数中的占比，还须另除以同位长素数总数。不能推广到旧算法的所有回退分支。

### 证书与可靠性

[Grid](../../lean/RaceDuoGrid.lean)、[Sound](../../lean/RaceDuoSound.lean) 和 [Bound](../../lean/RaceDuoBound.lean) 给出下述判据。$b=n.\mathrm{size}\ge36$ 时取一个低位在先的 $b$ 位字表示 $a$。令 $e=\lfloor(b+3)/6\rfloor,\ k=2^e,\ T=k^2$，则 $n<4T^3$。小输入用第七轮 decideAll，字长统一为 $\max(1,b)$。

1. 要求 $n>2$ 为奇数，$0<a<n$。用 [Gate](../../lean/RaceDuoGate.lean) 的两个雅可比符号做预筛，参数为 $(a-2)\bmod n$ 和 $(a+2)\bmod n$。乘积模 $n$ 为 1 时拒绝该字。仍须检查 $a^{n-1}=1$ 和 $V_{n+1}(a)=2$，均模 $n$，其中 $V_0=2,V_1=a,V_{j+2}=aV_{j+1}-V_j$。
2. 共用指数网格。分别取 $f(i)=a^{2i}$ 与 $f(i)=V_{2i}(a)$，对 $0\le i,j<k$，令 $m=k(j+1)$。检验所有 $f(m)-f(i)$ 都是单位。复用 Batch.sweep 和首一多项式余数树，把两个方向的乘积合并成一次最终 GCD。无因子证书、递归调用或扩环模幂。执行仍需两个总检验、两组点值及多项式运算。
3. 假设合数通过。令 $d$ 为最小素因子，$n=dq,\ d\le q$。在 $\mathbb F_d$ 的代数闭包取 $v+w=a,\ vw=1$，令 $X=\mathrm{ord}(a^2),Y=\mathrm{ord}(v^2)$。代数闭包仅用于证明。每个 $1\le h\le T$ 都能写成 $m-i$，故单位检查迫使 $X,Y>T$。由总检验及 [Roots](../../lean/RaceDuoRoots.lean) 的 Frobenius 分支，$2X\mid n-1,d-1$，$2Y\mid n+1$ 且 $2Y$ 整除 $d-1$ 或 $d+1$。
4. $X,Y$ 分别整除相邻的 $(n-1)/2,(n+1)/2$，故互素。若 $2Y\mid d-1$，则 $2XY\mid d-1$，从而 $q\ge d>2XY$。若 $2Y\mid d+1$，则 $2Y\mid q-1$，而 $2X\mid q-1$，故 $2XY\mid q-1$。两种情形都给出 $d\ge2T,\ q\ge2T^2$，与 $n<4T^3$ 矛盾。

### 成功质量与真实重放费用

[Split](../../lean/RaceDuoSplit.lean) 把总迹失败的每个参数映到两个不同的 $(p-1)$ 次单位根，故至多 $(p-1)/2$ 个。对素数，预筛在非零范围内恰好识别总迹条件。由 [Clean](../../lean/RaceDuoClean.lean)，迹碰撞可能来自指数差或指数和，故同时排除 $x^{2h}=1,\ 1\le h\le2T$。这些短周期根的并集至多 $8T^2$ 个，普通幂使用根本身，迹使用 $x+x^{-1}$ 的像。两侧共用一个参数，无需独立性假设。

令 $G$ 为成功参数数目，$D$ 为过预筛但失败的参数数目。[Rate](../../lean/RaceDuoRate.lean) 和 [Counts](../../lean/RaceDuoCounts.lean) 给出 $D\le16T^2,\ p\le2G+32T^2+1$。$b\ge36$ 时 $256T^2\le p$，因此 $G\ge3p/8$。即使把范围外的字也计入，每个素数的单次成功率均至少 $3/16$，独立重试的期望尝试数至多 $16/3$。$b\ge96$ 时有 $8bD\le G$，每次成功平均至多附带 $1/(8b)$ 次后端失败。小输入的选择结果与字无关，素数全部成功。

[Word](../../lean/RaceDuoWord.lean)、[Replay](../../lean/RaceDuoReplay.lean) 要求统一有限控制计划 P 的真实 Runs，且叶恰好是规定字长的所有字，结果与 choose 一致。设 $t_z$ 为实际树时间。以下各项保留严格不等号。

| 情况 | 须支付的费用或证明义务 |
| --- | --- |
| 合数最迟拒绝 | 所有完整字均拒绝，逐叶要求 $t_z+1<V(b)$，包括能进后端的字。 |
| 素数成功验证 | 同样要求 $t_z+1<V(b)$。验证时间不按成功率折扣。 |
| 素数制证与重试 | 每叶生成费用为 $t_z+\lvert z\rvert$，所有成功、早拒、晚拒叶的总和须严格小于 $U(b)$ 乘成功叶数。 |
| 非法证书 | 定长失败字直接拒绝。短串在缺位时拒绝，长串在检查尾部时拒绝，费用受完整叶的验证上界控制。 |

若每个素数输入上每叶生成费用至多 $F+\mathbf 1_{\rm open}W$，则 $b\ge96$ 时的充分条件为

$$128bF+(24b+3)W<24bU(b).$$

等价地，前端系数为 $16/3$，后端系数为 $1+1/(8b)$。$F$ 需含输入、取随机位、输出位、位长及参数、范围与符号运算、栈搬运和停机，$W$ 还须含两道总检验、下标、点列、树、模乘约化、GCD 及清理的增量。Duo.frozen 仅为有这些假设时的归约。尚无这样的完整机器和上界。

### 可达成本下界与模块复用

- [Barrier](../../lean/RaceDuoBarrier.lean) 对每个 $b\ge192$ 证明 $V(b)\le U(b)<k$。只要每个成功字至少花 $k$ 步，至少一个可达成功字违反验证时限，且即使忽略失败字也违反制证平均时限。若真实双栈总高度在各成功路径上曾达到 $k$，由 Batch.Profile.charged 即满足此前提。table 还给出任意位长阈值以上的素数见证。这排除了每项至少占一位且整表同时存放的布局。未排除压缩恒等式或改换阶证据。
- [Delayed](../../lean/RaceDuoDelayed.lean) 证明存在任意大的合数 $n=(4^r-1)/3=(2^r-1)((2^r+1)/3)$，其中 $r>3$ 为足够大的素数。取 $a=2$，符号积为零，$2r\mid n-1$ 且 $2^{2r}=1\bmod n$，迹恒为 2。两道总检验均通过，最终拒绝。delayedLeaf 在完整拒绝字上给出相同的条件栈高下界。特判 $a=2$ 可提前截断此族，因此不能由此排除其他实现。
- [Audit](../../lean/RaceDuoAudit.lean) 检查 $p=34359738451\equiv43\bmod72$。第七轮回退的单侧宽度 $H=10923$，本轮 $k=64$，每侧 $64$ 个小步点、$64$ 个大步点，两个方向共覆盖 $8192$ 个差，$a=4$ 成功。旧版确定性制证用一位，本轮用 36 位并引入重试。两种宽度对应不同运算，不能据此给出真实加速比。合数 $91625968981$ 在参数 2 上演示晚拒。
- E0a 可复用 incompatible、sound、safe、complete，将两个阶下界的来源替换为其他证明。E3 可复用 attempt_eq 及 delayedLeaf，预筛失败只否定当前字。F 可复用 Uniform.accepts、mass_bound、cancel、profit 和真实栈高下界。下一步的关键是压缩两个阶下界的核验，并处理全宽总幂和总迹的真实位成本。

### 云端复核与续算

起点 R0303，第七轮依赖 R0020。可用 git log -1 -- lean/RaceDuoDelayed.lean 定位本轮提交。以下命令从本轮目录运行。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd lean
sha256sum -c ../checkpoints/strict.sha256
for m in RaceDuoDensity RaceDuoBound RaceDuoRoots RaceDuoGrid RaceDuoSound RaceDuoClean RaceDuoSplit RaceDuoRate RaceDuoGate RaceDuoCounts RaceDuoWord RaceDuoReplay RaceDuoBarrier RaceDuoDelayed RaceDuoAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../verified/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译和内核重放各 15 项通过。最后检查点 ${WORKDIR}/checkpoints/strict.sha256 共 60 项复核通过。27 项公理检查仅见 propext、Classical.choice、Quot.sound。另检查小输入 $0\le n<4096$、原始分支 $0\le n<256,\ 0\le a<12$ 的安全性及大样例。

## 2026-12-13 · 第九轮，部分分解提阶、两行余类筛与认证成本

本轮用前驱一侧的已认证素因子换掉第八轮两张指数规模的碰撞表。提阶主过程不做 Lucas 总迹、扩环或多项式运算。可以保留合数余因子，回退在一些输入上仍会分解整个前驱。尚无全路径二次位时间上界。

### 已知部分与阶证据

设 $b=n.\mathrm{size}\ge36$，$T=2^{\lceil b/3\rceil}$。对 $n-1=RM$，已知素因子序列 $l$ 的乘积为 $M$，允许重复，允许 $\gcd(R,M)>1$。选一个低位在先的 $b$ 位字 $a$，要求 $0<a<n$。计算 $x=a^R\bmod n$，检查 $x^M=1$。判据本身见 [Walk](../../lean/RaceCoverWalk.lean) 与 [Test](../../lean/RaceCoverTest.lean)。

- 初始 $k=1$。处理表头素数 $q$ 时设余下表的乘积为 $S$。计算 $z=x^{kS}-1$。若为零则移除 $q$，否则将 $k$ 改为 $kq$，把差值乘入累积量。最终只对这批差值做一次 GCD。
- 对每个素因子 $d\mid n$，令 $D$ 为 $x$ 模 $d$ 的阶。若最终累积量为单位，归纳保持 $k\mid D\mid kqS$。零差给出 $D\mid kS$。非零差在模 $d$ 下仍然非零，故 $D/k\mid qS$ 且 $D/k\nmid S$。由 $q$ 为素数知 $q\mid D/k$。终点给出 $D=k$，所有素因子上阶相同。
- 令最终阶为 $H$。要求 $n<H^3$，由 $H\mid d-1$ 接入 Strip.minus。$H\mid M\mid n-1$，所以 $n\bmod H=1$。第七轮余类筛只须两行，依次使用余数 1 和 0，零余数行不可省。素数上只要 $a\ne0$ 且实际阶三次方超过 $n$ 就一定通过。
- [Fast](../../lean/RaceCoverFast.lean) 记住上次非零差的指数。紧接着遇到相同指数时，复用这次判定，累积量也不重复乘。quick_eq 对包括合数在内的全部输入成立。已证明提阶阶段调用模幂至多 $|l|<b$ 次，另付构造 $x$ 和总幂。每次指数不超过 $n-1$，故给定已认证分解后，该阶段按二进制展开最多是二次量级的环乘。这一计数没有计入求因子、验证因子或双栈位操作。

### 如何停止分解

[Count](../../lean/RaceCoverCount.lean)、[Pick](../../lean/RaceCoverPick.lean)、[SeedRate](../../lean/RaceCoverSeedRate.lean) 将证书覆盖性归约到一个只用长度和整数运算的停止条件。设

$$B=RT\min(T,2^{|l|}),\qquad 16bB\le n-1.$$

在素数 $p$ 上，非零失败字必有 $D<T$ 且 $D\mid M$。这样的 $D$ 至多 $\min(T,2^{|l|})$ 个，因为每个约数都是某个子序列的乘积。固定 $D$，至多 $RD$ 个参数满足 $a^{RD}=1$。取并得 $p\le G+B+1$，其中 $G$ 为成功字数。执行时无需枚举子序列或约数。所有 $b\ge36$ 均有 $16bT^2\le p-1$，所以即使直到 $R=1$ 才通过，停止条件也总能满足。

- 基线 run 逐次提取剩余数的最小素因子，达到停止条件即停。[Hint](../../lean/RaceCoverHint.lean) 允许替换候选来源，检查乘积与每个素因子的 Strip.decideAll，失败或不满足条件就用基线。外部给出的表在这里是数学接口，不能把其寻找、读取和验真免单。
- [Auto](../../lean/RaceCoverAuto.lean) 提供无需外部提示的确定性选取。取 $R=\gcd(n-1,32!)$，再取 $q=\gcd(M,1024!)$。若 $q=1$ 或 $q=M$ 就试 $[M]$，否则试 $[M/q,q]$。窗口为本轮实验选择，可更换。因子认证仍可能触发第七轮昂贵回退。字长小于 36 位对应的小输入复用 Strip.decideAll。
- [Audit](../../lean/RaceCoverAudit.lean) 固定失败反例。若绕过素性认证把 $l=[n-1]$ 当成单个素因子，$R=1,a=2$ 会使 341 和 91625968981 都通过原始 quick。verify、useHint 和 auto 均拒绝。仅有乘积正确不足以保证安全。

### 定量比较

四个第八轮输入均用参数 5。第八轮网格每个方向有 64 个小步点和 64 个大步点，共对应 8192 个差。这里只比较网格规模及提阶调用，未将它们换算为真实加速比。

| 输入 | 基线余因子 | 基线提阶模幂 | 自动余因子 | 自动认证的因子 | 自动提阶模幂 |
| --- | ---: | ---: | ---: | --- | ---: |
| 34359738473 | 1 | 4 | 4408 | 7794859 | 1 |
| 34359738451 | 1 | 6 | 150 | 346543、661 | 2 |
| 34359738421 | 1 | 6 | 420 | 81808901 | 1 |
| 34359738599 | 1 | 3 | 34 | 1010580547 | 1 |

四行都由 suggest 自动取得候选，检查了乘积、因子素性、停止条件和完整接受结果。另有 47 位素数 79164837199873 和 67 位素数 83010348331692982273，基线分别留余因子 18、576，已知部分含 42、57 个二因子，均与余因子不互素。参数 5 的提阶模幂经复用各只剩一次。

### 双栈费用与必要下界

[Replay](../../lean/RaceCoverReplay.lean) 的 Matches 和 frozen 适配基线及自动选择。逐素数有 $(8b-1)p\le8bG$。因此 $b\ge36$ 时，均匀 $b$ 位字单次成功率至少 $(8b-1)/(16b)$，第八轮为 $3/16$。独立重试的平均尝试数至多 $16b/(8b-1)$，进入后端的平均失败次数至多 $1/(8b-1)$。第八轮晚拒上界为 $1/(8b)$，要求 $b\ge96$，本轮未改善该项系数。

| 路径 | 必付费用与义务 |
| --- | --- |
| 素数成功验证 | 每条成功完整叶需 $t_z+1<V(b)$。 |
| 合数最迟拒绝 | 全部完整叶逐叶同界，包含认证失败后再走基线以及最终筛才失败的路径。 |
| 非法证书 | 定长非法字直接拒绝。短字缺位、长字检测多余位按重放编译器的完整叶支配界收费。 |
| 制证与失败重试 | 所有完整字的 $t_z+\lvert z\rvert$ 之和严格小于 $G U(b)$，包含零字、范围外和所有后端失败。 |

若每次必付 $F$、范围内非零字增付 $W$ 为真实生成费用的上界，则充分条件为

$$16bF+8bW<(8b-1)U(b).$$

$F$ 含输入与字长、随机位、写出、范围检查、搬栈、停机。$W$ 含选择参数、阶乘常量的实际装载及两次 GCD、分割取商、乘积和因子认证、候选失败时的额外搜索、最小因子及整除性检查、指数构造与比较、模幂及约化、差积及最终 GCD、两行判别式检查、回乘、试除、各次搬栈和清理。基线不使用阶乘窗口。尚无这些项的全路径 Runs 及严格上界。

- [Prime](../../lean/RaceCoverPrime.lean) 在基线上证明任意位长阈值以上有真实成功字。若按 $a^R$ 再 $x^M$ 两段二进制链，免费处理各自最高位仍有至少 $b-4$ 次平方。固定块宽 $K>0$、$b\le KN$、$18b\ge K+288$ 时，若各成功叶为这些平方支付 LucasSweep 三轨段的全价，两侧预算同时失效。用的是该实现已核验的真实段费用，不能推广到其他排程。
- [Composite](../../lean/RaceCoverComposite.lean) 对任意固定正整数 $m$，构造任意大的 $n=2p+1$，其中 $p$ 为素数，$n$ 为合数且与 $m$ 互素。令 $p\equiv m-1\bmod m$，$p\equiv m\bmod(2m+1)$，由中国剩余定理和狄利克雷定理取素数。此时 $2m+1\mid n$。基线在 $b\ge64$ 必须取到第二个因子，得到 $(1,[p,2])$。存在参数 2 的完整拒绝叶。若该叶为求 $p$ 的最小因子逐个尝试奇数至平方根，每项至少一独占步，则仅这些步骤就超过 $V(b)$。这不排除自动选取提前认证或其他因子算法。

E0a 可直接使用 exactOrder、shortSieve、certified 和 auto_safe。E3 可使用 family、need、composites 及伪造因子表反例。F 可将 auto、auto_safe、auto_complete 和 selection 交给 Cover.frozen，基线对应 choose、safe、complete 和 baseline。下一步优先压低因子认证与总幂的真实费用，同时研究不给出素因子表时能否交付等价的整除证据。

### 云端复核与续算

起点 R0304，依赖第八轮 R0037。本轮提交用 git log -1 -- lean/RaceCoverSeedRate.lean 定位。复核从本轮目录执行。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd final
sha256sum -c ../checkpoints/strict.sha256
for m in RaceCoverWalk RaceCoverTest RaceCoverCount RaceCoverPick RaceCoverSeedRate RaceCoverReplay RaceCoverFast RaceCoverPrime RaceCoverComposite RaceCoverHint RaceCoverAuto RaceCoverAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../checked/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

最终使用 RaceCoverSeedRate 文件名以保留既有的 RaceCoverRate。Lean 4.36.0 在全新输出目录严格编译及内核重放各 12 项通过，36 项公理检查仅见 propext、Classical.choice、Quot.sound。最后检查点 ${WORKDIR}/checkpoints/strict.sha256 共 48 项复核通过。另做 $0\le n<4096$ 的小输入交叉检查、$0\le n<256,\ 0\le a<12$ 的 quick 安全检查、八个大素数样例和伪造反例。

## 2026-12-13 · 第十轮，单素因子、短区间抽样与几何级数见证

本轮以第九轮为全域回退。新分支用一个已认证素因子的幂，免去末尾的差积 GCD。只要成功选中该分支且下文的 $Q^3>n$，证书位长至多 $32(\operatorname{size}(b)+4)^2$，其中 $b=\operatorname{size}(n)$。对每个 $b\ge36$ 位素数，包括所有回退，单次成功率至少 $1-1/(8b)$。该结果控制抽样与证书长度，尚无全路径严格二次机器上界。

### 单因子判据

[Factor](../../lean/RaceSoloFactor.lean)、[Test](../../lean/RaceSoloTest.lean) 接受如下已验证参数。取素数 $q$，$j\ge0,s\ge1$，令

$$H=q^{j+1},\quad E=rq^j,\quad Q=q^s,\quad n-1=EQ,\qquad 1<n<H^3.$$

不需要 $r$ 与 $q$ 互素。确认 $H\mid n-1$ 后，先对 $H$ 做 Cover.rows 的两行余类筛。命中立即拒绝。其余情况对 $0<a<n$ 计算 $x=a^E\bmod n$，若 $x=1$ 则拒绝该字，最后要求 $x^Q=1$。

1. 在 $\mathbb Z/n\mathbb Z$ 内，$y=\sum_{i<Q}x^i$ 满足 $y(x-1)=0$。因 $x\ne1$，$y$ 非单位。存在素因子 $d\mid n$ 使 $y=0\bmod d$。若 $x=1\bmod d$，就有 $d\mid Q$，与 $Q\mid n-1$ 冲突。几何级数与这个素因子只出现在证明里。
2. 模 $d$ 的阶 $D$ 整除 $rq^{j+s}$ 且不整除 $rq^j$。从积的约数分解得 $D=uv$，其中 $u\mid r$、$v\mid q^{j+s}$。于是 $v=q^i$ 且 $i>j$，故 $H\mid D\mid d-1$。若 $n$ 合成，$d$ 就是前面两行筛必捕获的真因子，矛盾。只须在一个素因子上建立阶下界。
3. 在素数 $p$ 上，失败恰为 $a^E=1$。由乘法群的循环性，这个子群恰含 $E$ 个元素，完整非零域中的失败率为 $1/Q$。对 $j=0,s=1$ 正好得到资料中单个大素因子的 $1/q$。短区间成功率另证，不能直接套用全域比例。

[Select](../../lean/RaceSoloSelect.lean) 依次试 $n-1$ 的二幂、三幂和第九轮候选表首项。二幂取 $j+1=\lceil b/3\rceil$，三幂取 $j+1=\lceil2b/9\rceil$。选择时要求 $16b\le Q$，核对参数和候选素性。一个成功候选只需认证一个不同素因子，找候选可能先有失败尝试。旧候选表所用的两个阶乘 GCD、Strip.decideAll 及回退开销仍在。没有假定快速分支覆盖所有素数。

### 不依赖解析猜想的短字计数

取 $A=8b$，低位在先的 $w$ 位字加一得到 $a\in[1,X]$，$X=2^w$。选择能证明 $A$ 乘失败数不超过 $X$ 的最短可用宽度。以下子群、点对、乘积树与约数枚举全部只用于证明。

- [Width](../../lean/RaceSoloWidth.lean) 的直接法要求 $X\ge AE$。因 $16b\le Q$，取 $w=\operatorname{size}(AE-1)$ 即可，且 $w\le b-1$。
- [Tail](../../lean/RaceSoloTail.lean)、[Ratio](../../lean/RaceSoloRatio.lean) 设 $X^2<p$，坏集合为 $B$。对公因数不超过 $K$ 的点对 $(u,v)$，模比值与 $\gcd(u,v)$ 唯一决定原点对，因为交叉积小于 $p$。比值仍在同一坏子群。公因数超过 $K$ 的点对至多 $\sum_{d>K}\lfloor X/d\rfloor^2\le X^2/K$。因此 $|B|^2\le EK+X^2/K$。取 $K=2A^2$ 且 $K^2E\le X^2$ 就够。[Short](../../lean/RaceSoloShort.lean) 在 $Q^3>n,b\ge192$ 时给出 $w\le\lceil b/3\rceil+2\operatorname{size}(b)+7$。
- [Mean](../../lean/RaceSoloMean.lean) 证明 $\sum_{a\le X}\tau(a)\le X(w+1)$，求和从 1 开始。去掉约数个数超过 $C=2^{2t}$ 的字，$t=\operatorname{size}(b)+4$。因 $C\ge2A(w+1)$，去掉的字至多 $X/(2A)$。
- [Tree](../../lean/RaceSoloTree.lean) 对剩余坏字集合 $S$ 取 $k=2^s$ 重乘积，这里的 $s$ 仅表示树深。要求 $X^k<p$。坏字乘积仍是 $E$ 次单位根，且无需模约化。第一次配对时，给定整数乘积 $u$ 的有序表示数至多 $\tau(u)\le C^2$。逐层平方这个约数上界，归纳给出 $|S|^k\le C^{sk} E$。
- [Pack](../../lean/RaceSoloPack.lean)、[Log](../../lean/RaceSoloLog.lean) 取 $w=\lfloor(b-1)/k\rfloor$，只需检查 $\operatorname{size}(E)+(t+2ts)k\le wk$。因 $2A\le2^t$，这保证 $|S|\le X/(2A)$。两类失败字相加即得目标。搜索上限为 $\operatorname{size}(b)$，选择满足条件的最大树深，再与前两条宽度取小。若 $Q^3>n$，则 $E^3<n^2$。当 $b-1>16t^2$ 时，用 $\operatorname{size}(b-1)-\operatorname{size}(16t^2)$ 作为可行深度见证，得到 $8t^2\le w<32t^2$。其余位长由 $b-1$ 直接控制。程序不需要判断任何抽样字是否光滑。
- [Rate](../../lean/RaceSoloRate.lean) 在第九轮回退上也消除零字和越界字，使用 $w=b-1$。非零失败数不超过第九轮的 $B_9\le(p-1)/(16b)$，所以前 $2^{b-1}$ 个正整数中失败比例至多 $1/(8b)$。小于 36 位时仍用确定性小输入决策。

### 与转交资料的关系

[Lamzouri、Li、Soundararajan 定理 1.1(2)](https://arxiv.org/pdf/1309.3595#page=2) 在 GRH 下给出子群外的小素数见证。本轮采用寻找子群外元素的思路，直接证明区间内坏字占比。第二批资料建议用多个坏字的乘积计数，本轮改用约数均值和二叉乘积树。[RankinBand 的 Lean 源码](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/EgyptianFractions/RankinBand.lean) 可供继续压缩字长时比较。没有导入外部预印本、GRH、ABC 或 Weak ETH 作为公理。

[Box](../../lean/RaceSoloBox.lean) 处理另一份资料的模平方归约。设 $S\subset[0,L)$ 非空，存在一个 $t\in S$ 使得至少 $|S|^3/(8L)$ 个 $0\le x,y<L$ 同时满足 $t,t+x,t+y,t+x+y\in S$。证明按非负差分组，两次使用有序对称性与一次柯西不等式。若 $2xy<p$，四个平方的二阶差模 $p$ 取代表元再除二就是 $xy$。这是有限组合和代数引理。[第 109 组文档](https://github.com/openai/math/blob/main/lean/docs/109.md) 给出的下界依赖 Weak ETH，[机器定义](https://github.com/openai/math/blob/main/lean/OAI/Computability/MultitapeWeakETH/Machine.lean) 中的背景与输入布局也需核对。尚未证明真实模平方可独立提取、四次调用的统一模拟成本或跨位置费用无重叠，不能据此宣称母题超时。

### 重放与时限

[Replay](../../lean/RaceSoloReplay.lean) 的 length 是最终选择的字长，精确取 $w$ 位并将其值加一。成功叶集合为 $G$，失败叶集合为 $D$，已证明 $(8b-1)|D|\le |G|$。第九轮以整个 $b$ 位域抽样时的逐素数保证是 $(8b-1)/(16b)$，现为 $(8b-1)/(8b)$。平均尝试次数至多 $8b/(8b-1)$。按真实树时间 $t_z$ 分账。

| 路径 | 义务 |
| --- | --- |
| 素数成功验证 | 每个成功字都要满足 $t_z+1<V(b)$。 |
| 合数最迟拒绝 | 每个完整字均须拒绝且 $t_z+1<V(b)$，包括筛未命中和全程回退。 |
| 非法证书 | 定长错误字直接拒绝。缺位与多余尾串用重放编译器的完整叶支配界。 |
| 素数制证和失败重试 | $t_z+w$ 含输出。成功叶上界 $C$、失败叶上界 $W$ 时，$(8b-1)C+W<(8b-1)U(b)$ 即充分。 |

$C,W$ 均须覆盖实际发生的输入、计算位长、提取二幂三幂、阶乘 GCD、候选试验、核认证、可能重复搜索与完整分解、参数乘方比较、选字长、随机位与加一、两行筛、两段幂、全部模乘约化、栈搬运、清理及停机。候选选择最迟需要在取足随机位前完成，不能以抽样成功率抵消。Solo.frozen 需要真实有限控制计划、Runs 及以上费用界。

[Bill](../../lean/RaceSoloBill.lean) 同时覆盖新判据和回退采用的两个总幂指数 $u,v$，其中 $uv=n-1$。按二进制链逐次平方时，即使免费跳过两段的最高位，仍有至少 $b-4$ 次平方。若所有成功叶都为这些平方支付 LucasSweep 三轨排程的全价，固定块宽 $K>0$、$b\le KN$ 且 $K+288\le18b$ 时验证与制证预算同时失效，有任意大的素数成功叶见证。此下界限于该实现，不能排除融合计算。

### 样例、反例与用途

[Audit](../../lean/RaceSoloAudit.lean) 的长度为真实选择的随机字位数，不表示机器运行步数。前四行参数为 5，最后一行为 3。

| 输入 | 第九轮位数 | 直接计数 | 加比值法 | 加乘积计数 |
| --- | ---: | ---: | ---: | ---: |
| 34359738473 | 36 | 21 | 21 | 21 |
| 34359738451 | 36 | 25 | 25 | 25 |
| 34359738421 | 36 | 17 | 17 | 17 |
| 34359738599 | 36 | 14 | 14 | 14 |
| 79164837199873 | 47 | 27 | 27 | 27 |
| 83010348331692982273 | 67 | 35 | 32 | 32 |
| $3091\cdot2^{4096}+1$ | 4108 | 1396 | 722 | 256 |

第二行从第九轮的 346543、661 两项改为仅核验 346543，余因子 99150。最后一行 $q=2,j=1369,s=2727,r=3091$，为二幂结构样例，不能外推到一般输入。云端先用临时脚本 SoloSample.py 搜索 $k\equiv1\bmod6$、$1\le k<100000$、指数 4096、底数 3 的候选，再由 Lean 执行测试。固定样例已完整写入 Audit，复核不依赖搜索脚本。

- $153=9\cdot17$，$H=8,E=76,Q=2,a=19$ 时 $x=118$，$x^2=1\bmod153$，但 $\gcd(x-1,153)=9$。不需要计算这个 GCD，两行筛已经命中。$121=11^2,H=5,E=24,Q=5,a=3$ 也通过两道幂检验，不能省去余类筛。若去掉 $Q$ 与模数互素前提，模 9 的 4 是非平凡三次单位根，模 3 却等于 1。
- E0a 可复用 Valid.oneFactor、sound、exactBad、packed 及 polylog。E3 可将 Cover.rows 前移，复用两个伪阳性样例及 Box.dense。F 可复用 Uniform.losses、profit 和 frozen。尚待处理任意输入上的廉价因子认证与两段模幂。

### 云端复核与续算

起点 R0074，第九轮依赖 R0040。本轮提交由 git log -1 -- lean/RaceSoloLog.lean 定位。从本轮目录执行下列命令。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceSoloFactor RaceSoloTest RaceSoloTail RaceSoloRatio RaceSoloWidth RaceSoloShort RaceSoloSelect RaceSoloRate RaceSoloMean RaceSoloTree RaceSoloPack RaceSoloLog RaceSoloReplay RaceSoloBox RaceSoloBill RaceSoloAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

最终在新目录严格编译并由内核重放各 16 项。Lean 4.36.0，35 项公理检查仅见 propext、Classical.choice、Quot.sound，最后检查点 ${WORKDIR}/checkpoints/strict.sha256 共 64 项复核通过。另有 $0\le n<4096$ 小输入交叉检查，$0\le n<256,0\le a<16$ 的二幂分支检查及表内大样例。样例为执行检查，一般结论由定理证明。

## 2026-12-13 · 第十一轮，按底数实际范围缩短抽样并核对重放燃料

沿用第十轮的判据与回退。[Pick](../../research/uniform/lean/RaceFoldPick.lean) 的 pick 对每个输入满足 $1\le\mathrm{pick}(n)\le\mathrm{Solo.length}(n)$。对每个素数存在成功字，$b=\operatorname{size}(p)\ge36$ 时单次失败率仍至多 $1/(8b)$。换字长不影响 Solo.safe 对任意合数的可靠性。这里的全覆盖依赖原回退，尚未实现全域廉价找因子。新增分支缩短字长，不提供自然覆盖率的新估计。

### 如何用上转交的短字资料

[Tree](../../research/uniform/lean/RaceFoldTree.lean)、[Rate](../../research/uniform/lean/RaceFoldRate.lean)、[Width](../../research/uniform/lean/RaceFoldWidth.lean) 用约数均值控制短区间，允许每个素数固定一个非零缩放 $u$。设真实随机位数 $w$，底数单射编码到 $[1,2^{w+g}]$，坏字满足 $(au)^d=1$，$d>0$ 且 $\operatorname{size}(d)\le D$。令

$$A=8b,\quad t=\operatorname{size}(16b-1),\quad C=t+g+\operatorname{size}(w+g).$$

- 若 $\tau(a)>2^C$，则 $\tau(a)\ge 2A\,2^g(w+g+1)$。以 Solo.expensive 得此类底数个数乘 $2A$ 至多 $2^w$。
- 其余坏底数组成 $S$。乘积树每层把缩放平方，深度 $h$ 满足 $(w+g)2^h<b$ 时所有乘积小于 $p$。沿用 Solo.double，得 $|S|^{2^h}\le 2^{Ch2^h}d$。若 $(t+Ch)2^h+D\le w2^h$，则 $2A|S|\le2^w$。两类合并得总失败数乘 $A$ 至多 $2^w$。机器不用枚举约数或建乘积树。
- 对每层令 $y=\lfloor(b-1)/2^h\rfloor$，候选 $w=t+(t+g+\operatorname{size}(y))h+\lfloor D/2^h\rfloor+1$。找不超过 $\operatorname{size}(b)$ 的最大可行深度，并检查容纳条件。由于 $w+g\le y$，这足以支付上述 $C$。普通分支用 $d=E,g=0$，有可行深度才和旧宽度取小。没有证明选出的深度使全机时间最少。
- $n-1=EQ$ 且 $Q^3>n$ 时由 $E^3<n^2$ 得 $\operatorname{size}(E)\le\lceil2b/3\rceil$。$b\ge192,g\le7,D\le\lceil2b/3\rceil+4$ 时至少深度零可行。不能用 $H^3>n$ 代替该条件。例如 $n=17,q=2,j=2,s=1,r=2$ 时 $H=8,E=8,Q=2$，$H^3>17$ 而 $Q^3<17$，且 $E^3>17^2$。这反驳单用结构条件的推论，未声称该例经过大输入门禁。

[Word](../../research/uniform/lean/RaceFoldWord.lean)、[Mark](../../research/uniform/lean/RaceFoldMark.lean) 将固定低位数 $f$ 和保留的高位数 $w$ 分开。给定 $r<2^f$，高位值 $i<2^w$ 编码为 $8(2^f(2^w+i)+r)+3$，故 $g=f+4$。若旧实现先读 $w+f$ 位再改写，令 $i=\lfloor j/2^f\rfloor$，每个 $i$ 至多 $2^f$ 个原像。两种读法均有失败率界。前筛与主判据若只损失十二次根或 $d$ 次根，则并入 $12d$ 次根，额外预留 4 位。若缩放或低位随高位改变，不能直接使用这个定理。

### 对照与复用

[Audit](../../research/uniform/lean/RaceFoldAudit.lean) 用内核核对 131072 位参数。下表是公式选宽，普通列用 $D=\lceil2b/3\rceil$，标记列另加 4。各列按相同 $b$ 计算，没有假定某个具体素数恰好达到指数上界。

| $b$ | 第十轮乘积树 | 普通新候选 | 新标记随机位，固定 3 位 |
| ---: | ---: | ---: | ---: |
| 16384 | 1023 | 495 | 841 |
| 65536 | 1023 | 883 | 925 |
| 131072 | 1023 | 921 | 970 |
| 262144 | 2047 | 961 | 1668 |
| 1048576 | 2047 | 1705 | 1768 |

- E0a 可用 Fold.marked、rewrite、Audit.focused。按 E0a 工作树 R0198 的 RootPower、RootWidth 公式，131072 位时冗余参数 3 的 1014 位方案在改写 3 位后只由原界推出 $1/(2b)$。按资料将冗余升至 5 可用 1667 位。新方案以 970 位随机数合成 973 位字再打标记，保留旧改写器则读 973 位。两者均满足 $1/(8b)$。尚须接入实际扫描轨迹、检查旧机器额外布局限制和前筛失败蕴含式。未改 E0a 工作树。
- 具体输入 $3091\cdot2^{4096}+1$ 有 4108 位，$E$ 占 1381 位，旧选宽 256，新选宽 208，底数 3 通过。34359738451 仍为 25 位，91625968981 仍回退为 36 位。另核对 $0\le n<4096$ 的小输入和全部 8 个低位模式的 256 个高位样例。执行检查与一般定理分列。
- E3 可用 [Bill](../../research/uniform/lean/RaceFoldBill.lean) 的 reject 和 [Visit](../../research/uniform/lean/RaceFoldVisit.lean) 的 latest。F 可用 account、byStage、[Replay](../../research/uniform/lean/RaceFoldReplay.lean) 的 Uniform.losses、profit、frozen。借鉴转交资料按首个出口计费的思路，在本项目重放模型中直接证明有限求和恒等式，无外库机器模拟常数。

### 真实机器与剩余预算

[Fuel](../../research/uniform/lean/RaceFoldFuel.lean) 的 Skip 要求连续 $f$ 次抛币的真假后继逐次相同。以原入口和跳过它们的入口分别编译，结合 Plan.gen_fuel、ver_fuel 得冻结 run 在所有燃料值下的等式。相同后续完整字，原制证成功与失败都多 $2f$ 步，验证多 $f$ 步。后续验证字可非法，前缀自身缺位时原机在已读位数加 2 步拒绝。$f=3$ 对应 6 步和 3 步。原先会写栈、再被改写的低位不一定满足 Skip。普通字长减少 48 位也不能据此声称整机节省 96 步。

令 $t_z$ 为含停机的重放树时间，$G$ 为成功叶，$D'$ 为失败叶。验证按 $t_z+1$，制证按 $t_z+|z|$。设每个叶实际访问编号小于 $\mathrm{stop}(z)$ 的阶段，按这些访问的费用总和来控制完整路径。

| 路径 | 必须兑现的费用 |
| --- | --- |
| 合数最迟拒绝 | 全部完整字的验证费用逐字严格低于 $V(b)$，包含最后才拒绝和回退。 |
| 素数成功验证 | 成功字也逐字检验同一严格界，不能以抽样概率抵扣。 |
| 非法证书 | 任意截短、超长或内容错误字都拒绝，其时间由某个完整叶支配，含读空和停机。 |
| 制证成功与重试 | $(A-1)|D'|\le|G|$。若成功和失败各至多 $C_1,W$ 步，则 $(A-1)C_1+W<(A-1)U(b)$ 充分。也可将全部叶实际访问的阶段费用总和记为 $B$，用 $AB<U(b)(A-1)2^w$。 |

所需真实账单仍包括输入扫描、候选搜索与认证、阶乘 GCD、回退分解、旧宽度与新深度的搜索和比较、底数装载、前筛、模幂与约化、栈搬运、输出、清理和停机。尚无统一有限控制表及对应 Runs 上界。Fold.primes 把第十轮逐次支付 LucasSweep 全价的条件下界移到新字长，任意大素数上存在成功叶，固定块宽的该排程会同时失去验证与制证时间界。该条件没有覆盖融合实现。尚未完成冻结命题，也未打包成 64 文件以内的提交。

### 云端复核与续算

起点和第十轮依赖为 R0039。本轮提交由 git log -1 -- lean/RaceFoldVisit.lean 定位。从本轮目录执行下列命令。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceFoldTree RaceFoldRate RaceFoldWidth RaceFoldWord RaceFoldMark RaceFoldPick RaceFoldReplay RaceFoldFuel RaceFoldBill RaceFoldVisit RaceFoldAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 独立严格编译并由 leanchecker 重放 11 个模块，28 项公理审计仅见 propext、Classical.choice、Quot.sound。${WORKDIR}/checkpoints/strict.sha256 记录 44 项，已全部复核。

## 2026-12-13 · 第十二轮，两栈逐步下界与重复素因子分支

这轮取得两个独立结果。第一，存在任意大素数使第十一轮走全宽回退，并在这族输入上证明一类双栈模幂实现的必要步数超过冻结预算。第二，增加一个可先于大候选核验的重复素因子分支。它确实绕过部分回退，但仍有无界的遗漏族。没有假定 Weak ETH、GRH 或外库预印本成立。

### 可达输入与固定布局的范围

[Family](../../research/uniform/lean/RaceStepFamily.lean) 取 $q=1031$，由狄利克雷定理取任意大的素数 $p\equiv1+10q^2\bmod 12q^2$。前驱仅含一个 2 且不含 3，故 dyadic 和 triadic 的高度整除条件失败。由于 $q>1024$，两次阶乘 GCD 后候选表的首项仍被 $q^2$ 整除。该项不可能为素数，Solo.select 必为空。于是 $b=\operatorname{size}(p)\ge1024$ 时 Fold.pick 恰是 $b-1$，每个 $a=1,\ldots,2^{b-1}$ 只有一个对应的字，且 $a<p$。由 Fold.Uniform.losses，成功叶至少占一半。以上没有要求进展较慢的回退程序已经通过严格时限。

[Binary](../../research/uniform/lean/RaceStepBinary.lean) 令实际两段指数为 $u,v$，$uv=p-1$。记 $T(n,i)=\lfloor n/2^{\operatorname{size}(n)-1-i}\rfloor$，只取到该段末尾。从 $a$ 出发，第一段为 $e_i=T(u,i)$，第二段从共同端点 $u$ 开始，为 $e_i=uT(v,i-\operatorname{size}(u)+1)$。每个新指数严格增加，$e_{i+1}\le2^{i+3}$。这是 Strip.binary 的返回值序列，允许单个指数位所需的平方、条件乘法、约化都融合完成。更一般的固定指数安排只要满足上述增量和增长条件，也可用 Schedule。

[Clock](../../research/uniform/lean/RaceStepClock.lean) 的 Stored 条件如下。令 $L=b-2\operatorname{size}(b)-12$。在成功字 $z$ 的实际执行中能按次序读出前 $L+1$ 个值。时间点可以随字变化。相邻时间点的 A 栈各自等高，B 栈也各自等高，中途两栈高度任意。读出函数是两栈各自顶部固定长度二进制字的固定线性组合，低位在栈顶，可只用其中一栈。读出值模 $p$ 等于 $c_i a^{e_i}+d_z$，其中非零缩放 $c_i$ 可随轮变化、与字无关，平移 $d_z$ 可随字变化、轮内共用。覆盖标准表示、这类固定拆分和蒙哥马利冗余代表。仅有最终输出正确并不蕴含 Stored。改变布局、跨多个指数位直接跳转、改变驻留状态解码、全程短字等情况须另证。

### 从指令到同一批成功字

1. [Stack](../../research/uniform/lean/RaceStepStack.lean) 对重放控制表逐条执行，记录输入、选择带、两栈的变化。每次最多入栈或出栈一位，其他操作保持栈。任意 $t$ 步区间的首尾两栈都有未变后缀，四个变化前缀长度之和至多 $t$。编译制证时额外输出指令不改变栈。
2. [Delta](../../research/uniform/lean/RaceStepDelta.lean) 若两端各栈等高且 $t\le2m$，两栈各自的变化深度之和至多 $m$。按深度 $j,m-j$ 分配，读出差值模 $p$ 最多有 $4(m+1)2^m$ 种。允许重复读、任意中间计算、提前折返和两栈共同负担。
3. [Roots](../../research/uniform/lean/RaceStepRoots.lean) 对每个差值 $\delta$，多项式 $c_{i+1}X^{e_{i+1}}-c_iX^{e_i}-\delta$ 首项非零，根数至多 $2^{i+3}$。取 $m=L-i$，每轮能在 $2m$ 步以内完成的成功字至多 $(b+1)2^{L+5}$。
4. [Mass](../../research/uniform/lean/RaceStepMass.lean) 对所有 $i<L$ 取并集，至多 $2^{b-1}/64$ 个字。至少 $31/32$ 的成功字逐个避开所有例外。这些字在同一条路径上支付互不重叠的费用，得到 $t_z\ge L^2$。不需要假设各轮独立，也没有把不同输入的最坏费用相加。
5. [Limit](../../research/uniform/lean/RaceStepLimit.lean)、[Machine](../../research/uniform/lean/RaceStepMachine.lean) 证明 $32U(b)<31L^2$，并且 $V(b)\le U(b)$。按原计划编译后，在这批成功字上，冻结 run 给到验证燃料 $V$ 和制证燃料 $U$ 时都仍返回 none。另按全体叶的费用和证明制证 Pays 失败，即使让失败字与全部未计工序免费也不够。第十一轮需要逐平方支付 LucasSweep 全价的假设，本轮只用指令和存放条件。没有排除所有双栈机器。

[Skip](../../research/uniform/lean/RaceStepSkip.lean) 进一步允许各字跳过不同的阶段。对第 $i$ 个保留区间只需有相同的差值读出式和等高的端点。若有 $k$ 段不能提供这种关系，则 $t_z+2Lk\ge L^2$。因此满足严格验证时限时，至少 $31/32$ 的成功字各自必须满足

$$6k+12\operatorname{size}(b)+96\ \ge\ b.$$

这里 $k$ 数的是不满足上述区间条件的段数。它可以来自多位融合、改换布局或其他原因，不是必须少做的平方次数。分界值如下，位长参数行不主张该族在每一给定位长都存在。

| 位长 | $L$ | 全保留时必要步数 $L^2$ | 由 $3U\le2b^2+24b$ 得到的上限 | $k$ 至少 |
| ---: | ---: | ---: | ---: | ---: |
| 1053 | 1019 | 1038361 | 747630 | 138 |
| 4096 | 4058 | 16467364 | 11217578 | 641 |
| 131072 | 131024 | 17167288576 | 11454294698 | 21794 |
| 1048576 | 1048522 | 1099398384484 | 733016140458 | 174705 |

### 在大候选核验前识别重复因子

[Peel](../../research/uniform/lean/RaceStepPeel.lean)、[Rescue](../../research/uniform/lean/RaceStepRescue.lean) 对 $b\ge36,n\bmod4=3,n\bmod3=2$ 的输入，取原首项 $m$，试 $q=\gcd(m,2048!)$。仅当 $1<q<m,q\le2048$ 时继续。此时已知原首项为合数，且其余两个入口不适用。从高到低检查 $q^{2^i}$ 是否整除当前余数，整除就除去，并累加指数。恰有 $\operatorname{size}(\operatorname{size}(n-1))$ 层，得到 $n-1=rq^k$ 且 $q\nmid r$。不要求分解 $r$。令

$$j=\left\lfloor\frac{b-1}{3(\operatorname{size}(q)-1)}\right\rfloor,\quad s=k-j,\quad E=rq^j,\quad Q=q^s.$$

自然数减法截零。仍须经 Solo.admit 核验素因子、乘积、正指数、$16b\le Q$ 与 $n<(q^{j+1})^3$。成功后复用两行筛、两段幂和短字计数。任何条件不符则沿用 Fold。Step.safe、bounds、rate、witness 证明合数零误收、字长正且不增、每个 $b\ge36$ 位素数失败率至多 $1/(8b)$ 以及每个素数有成功字。

[Audit](../../research/uniform/lean/RaceStepAudit.lean) 对 $p=2026\cdot1031^{104}+1$ 内核证明素性、原选择器回退、原长 1052、新长 130 和底数 2 通过。参数 $j=35,s=69$。云端另执行 Cover.parts、Cover.check 及两段长度检查。原回退取 42 个列表项，含重复因子。新增分支只要求核验 1031，未必只做一次候选计算。前后两段按二进制幂链均需 1051 次平方。原大样例直接连同选择器求值的探针 60 秒超时，随后用整除性定理证明选择结果，并将回退算术单独执行。墙钟超时不作为冻结费用下界。

[Remain](../../research/uniform/lean/RaceStepRemain.lean) 另取 $p\equiv1+4\cdot1031^2\bmod24\cdot1031^2$，此时 $p\bmod8=5$。新入口不启动，原二幂、三幂和大首项也都失败。由此得到新算法的任意大全宽回退素数，以及同一 Stored 条件下的双预算障碍。无界族不能直接推出自然密度。

### 四类费用与接入

- 素数成功验证按完整叶 $t_z+1$。新下界只依赖可达成功叶。E0a 可接 Step.rescue、Step.rate，优先研究跨多位融合和变化布局。
- 失败重试与成功制证均按 $t_z+|z|$。新判据继续有 $(8b-1)\cdot\#失败\le\#成功$ 的计数推论。Step.fail 和 still 在所述存放条件下已使成功叶单独超过总预算。F 可复用 Step.compiled、partialCost 和 bypass。
- 合数最迟拒绝仍需所有完整叶逐字计费，包含因子不适用、核验失败后的全回退、两行筛未命中、末次模幂才拒绝。E3 可用两族对照校验选择分支。这里没有推出合数路径上的新时间上界。
- 非法证书由定长规范和重放编译器处理，读空、尾串、内容错误及停机都要计入。完整叶支配还需实际计划及完整叶时间证明。
- 真实上界尚欠输入与调度、两次旧阶乘 GCD、额外 GCD 与常数装载、每层幂生成、整除与商、候选验证、宽度选择、所有模乘与约化、加一、栈搬运、回退和停机。若复用旧候选或中间幂，也要支付保存和恢复费用。新增字长优势不能换算为整机净节省。未构造满足时限的机器对，未打包或提交冻结命题。

### 云端复核与续算

起点 R0305，第十一轮依赖 R0121。本轮提交可用 git log -1 -- lean/RaceStepMachine.lean 定位。临时探针 python3 StepSample.py 枚举 k 为 3、104，r 从 2 到 49999 步长 4，取 n=r·1031^k+1，要求至少 36 位、模 12 为 11、底数 2 的总幂为一且指数除 1031 后为非一。每个 k 取首个通过者。该搜索仅用于找样例，复核直接使用 Audit 内的固定值。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceStepFamily RaceStepStack RaceStepDelta RaceStepRoots RaceStepClock RaceStepMass RaceStepLimit RaceStepBinary RaceStepSkip RaceStepMachine RaceStepPeel RaceStepRescue RaceStepRemain RaceStepAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

在独立目录以 Lean 4.36.0 严格重编、leanchecker 内核重放 14 个模块。34 项公理审计最多使用 propext、Classical.choice、Quot.sound。${WORKDIR}/checkpoints/strict.sha256 共 56 项复核通过。日志在同目录的 logs/ 下。

## 2026-12-13 · 第十三轮，独立阶证书与交替用栈的必要步数

本轮采用转交资料中独立阶证书、稀疏检查点和对齐栈高的思路。全部项目结论从已有 Lean 依赖推导。没有引入外部数论猜想或其他机器的模拟常数。新增文件均以 RaceTurn 开头，命名空间为 BitRace.PlusTrace.Turn。

### 让验证器只检查一个剩余类

[Order](../../research/uniform/lean/RaceTurnOrder.lean) 给出不要求知道底数来源的判据。取 $b=n.\mathrm{size}$，检查 $1<n,\ 1<q<n,\ j<b,\ 0<D\le b,\ 0<y<n$。令 $H=q^{j+1}$，检查 $H\mid n-1,\ H^3>n$，由 Strip.decideAll 认证 $q$ 素，保留 Cover.rows 两行筛且要求未找到因子。最后要求

$$z=y^{q^j}\ne 1,\qquad z^{q^D}=1\pmod n.$$

由于 $\gcd(q^D,n)=1$，Solo.witness 给出素因子 $d\mid n$ 使 $z\ne1\bmod d$。此处不能直接假定非一的剩余类在某个素因子上仍非一。用上面的互素条件排除素数幂上的提升。于是 $y\bmod d$ 的阶整除 $q^{j+D}$ 而不整除 $q^j$，故 $H\mid d-1$。若 $n$ 合成，这与 Strip.exclude 矛盾。省略两行筛会误收 $153=9\cdot17$，取 $q=2,j=2,D=1,y=19^{19}\bmod153$，此时 $8\mid152,\ 8^3>153,\ z=118,\ z^2=1\bmod153$。

[Scan](../../research/uniform/lean/RaceTurnScan.lean) 与 [Make](../../research/uniform/lean/RaceTurnMake.lean) 在旧 Valid 作业 $n-1=rq^{j+s}$ 上令 $X_i=a^{rq^i}\bmod n$。照旧检查范围、两行筛、$X_j\ne1$。从 $X_j$ 开始以 $D$ 为步长找第一次变一的区间，末块截至 $s$。若命中，左端 $k$ 满足 $D\mid k,\ k<s,\ X_{j+k}\ne1,\ X_{j+k+D}=1$，输出 $y=X_k$。抵达一以后再取幂仍为一，故提前停下与旧测试 $X_{j+s}=1$ 等价。未命中就失败。提取时 $k=0,j$ 直接使用保留值，其他情形从不超过 $k$ 的最近一个保留值重新推进。此处制证器也完成判定，避免在合数上输出成功。

[Lag](../../research/uniform/lean/RaceTurnLag.lean) 另证当 $D=j>0$ 时可保留相邻两项 $X_k,X_{k+j}$，新端点变一时直接交出前者，否则向前滚动。最后不足 $j$ 的块也成立。rolling_eq 对所有底数和模数证明与通用提取结果相同，无需成功后补幂。滚动时上一项、当前项和正在计算的新项需要实际存储，未证明可在两栈上免费轮换。

[Protocol](../../research/uniform/lean/RaceTurnProtocol.lean)、[Link](../../research/uniform/lean/RaceTurnLink.lean) 的生成与验证共用选择规则，先 Step.rescue，再 Solo.select。若有作业，生成器从 Step.width 位取 $a=1+\mathrm{read}(z)$，输出补足至 $b$ 位的低位在前的 $y$。双方把公共分块参数截入 $[1,b]$。否则保留原重放字。Order.generate_eq、exactHit、passes、safe、complete、loss 分别保证滚动实现等价、每字成功标志不变、生成的证书能通过、任意接受串对应素数且满足长度限制、所有素数存在成功字、$b\ge36$ 的素数上失败字至多 $2^{\mathrm{width}}/(8b)$。这保持了原有全域语义覆盖，没有扩大快速选择器的自然覆盖率。独立判据本身只用 $H$，统一选择器依然要找作业、认证因子并在未命中时回退。

### 样例、接口与四类费用

[Audit](../../research/uniform/lean/RaceTurnAudit.lean) 重用第十二轮证明为素数的 $2026\cdot1031^{104}+1$，$b=1053,\ j=35,\ s=69,\ a=2$。表内每次正指数二进制幂只计 $\mathrm{size}(e)-1$ 次平方，未合并相邻指数。样例最早变一在末端，故扫描费用按全部 69 层计算。对新方案记 $f(i)=\lfloor\log_2(1031^i)\rfloor$，制证平方数为 $10+f(35)+(k/D)f(D)+f(69-k)+f(k')$，其中 $k'=k-35$ 若 $k\ge35$，否则 $k'=k$。验证为 $f(35)+f(D)$。

| 方案 | $k$ | 制证主链平方 | 验证主链平方 | 随机位 | 证书位 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 第十二轮重放 | — | 1051 | 1051 | 130 | 130 |
| $D=1$ | 68 | 1380 | 360 | 130 | 1053 |
| $D=5$ | 65 | 1350 | 400 | 130 | 1053 |
| $D=35$ | 35 | 1050 | 700 | 130 | 1053 |
| $D=69$ | 0 | 1050 | 1040 | 130 | 1053 |

- 素数成功时，[Emit](../../research/uniform/lean/RaceTurnEmit.lean) 的四状态代码从已耗尽随机带、A 栈恰为待发字、输出空的入口，精确使用 $2b+2$ 步，含读空和停机。本例 2108 步，未含整理栈的代价。[Receive](../../research/uniform/lean/RaceTurnReceive.lean) 在输入和证书尚未消费时同步装入，正确长度经 $4b+2$ 步把两串逆序放入各栈交给后端，本例 4214 步。十二状态示例地址 3 暂以拒绝占位。选择分支若已读入输入，不能再次免费使用输入带。
- 失败重试要支付失败字的实际费用。令成功、失败字数为 $S,F$，等长字制证费用为 $(\sum_{\rm ok}g+\sum_{\rm fail}g)/S$。若逐字上限分别为 $C_s,C_f$，由 $F/S\le1/(8b-1)$ 得 $G\le C_s+C_f/(8b-1)$。失败在 $X_j=1$ 可早停，在末块仍非一则付完整扫描。不能把概率直接用作逐字费用。
- 合数上无成功字，独立验证最迟须预算至第二段幂检查及拒绝停机。选择失败还有旧全宽分支。合数无误收不提供时间保证。
- 非法长度在上述定长接收入口精确用 $4\min(b,|c|)+3$ 步拒绝，含停机，不扫描任意长尾串。等长非法字可深入到最后一项算术检查。回退入口的长度规则不同。

尚缺统一调度、阶乘 GCD、参数提取与整除、因子认证、两行筛、商和幂的生成、模乘与约化、寄存值的保留和搬运、早停分支及算术后端停机等实际费用。表中差值不能推成真实位时间的净节省，旧重放编译器也未自动覆盖这对新语义函数。

### 两位融合和交替用栈

[Race](../../research/uniform/lean/RaceTurnRace.lean) 取任意大的素数 $p\equiv1+4\cdot1031^2\bmod24\cdot1031^2$。其模 8 为 5，模 3 为 2，前驱保留 $1031^2$。第十二轮与前一轮的选择器都不中，宽度为 $b-1$。本轮的必要条件针对服从 Step.Uniform 的重放计划在此类回退素数上的实际执行。

[Trace](../../research/uniform/lean/RaceTurnTrace.lean) 在每个成功字上允许逐阶段任选 A 栈、B 栈或不保留。时刻随字单调变化。每栈可留固定长度的栈底区域，其上整个字低位在顶，模 $p$ 等于 $c_j a^{e_j}$，每阶段可从预定的至多 $b+1$ 个非零系数中任选。相比第十二轮允许交替用栈、动态高度和选择缩放，但不再允许任意逐字平移、任意固定顶窗或两栈线性组合。两个结论互补。

1. [Meter](../../research/uniform/lean/RaceTurnMeter.lean)、[Shift](../../research/uniform/lean/RaceTurnShift.lean) 只给实际发生变化的栈记一步。对同一栈前后两次选用，中间可以使用另一栈。设变化前缀长度为 $u,v$，本栈费用为 $t$，则 $u+v\le t$。把短端乘以 $2^{|u-v|}$ 使共同后缀对齐。若 $t+|u-v|\le2m$，则两前缀至多 $m$ 位，差值至多 $2^{m+1}$ 种。两个栈的时间段即使交叠，费用也没有重复。
2. [Roots](../../research/uniform/lean/RaceTurnRoots.lean)、[Profile](../../research/uniform/lean/RaceTurnProfile.lean) 取 $K=\lfloor(b-5)/4\rfloor$。直接计算总幂 $p-1$ 时只看 $1\le j\le2K$ 的两位端点 $e_j=\lfloor(p-1)/2^{b-1-2j}\rfloor$。对 $i<j$，早期直接用差多项式的次数。晚期取 $M=2^{b-1-2i}, h=4^{j-i}, r=(p-1)\bmod M, s=h((p-1)\bmod (M/h))$。对每个非零 $y$ 令 $x=ay^M$，则 $a^{e_i}=x^{e_i}y^r,\ a^{e_j}=x^{e_j}y^s$。因 $r\bmod8=4,\ 8\mid s$，固定 $x$ 后差多项式非恒定，次数至多 $M$。计数所有 $(a,y)$ 后约去 $p-1$，无需 $y\mapsto y^M$ 为置换。两界取优，得到分值 $C(i,j)=\max(b-2j,2i)$。
3. [Mass](../../research/uniform/lean/RaceTurnMass.lean) 对所有阶段对、缩放及对齐移位同时取并，令 $R=6\mathrm{size}(b)+10$，例外不超过全体字的 $1/64$。至少 $31/32$ 的成功字上，每个同栈相邻选用对都满足 $2C(i,j)\le t+|u-v|+2R$。没有跨字叠加最坏费用。
4. [Sum](../../research/uniform/lean/RaceTurnSum.lean)、[Targets](../../research/uniform/lean/RaceTurnTargets.lean) 令 $\Delta$ 为两个栈各自连续选用时的高度差绝对值之和，$m$ 为遗漏阶段数，$N$ 为总阶段数。对这同一批字的每一条实际路径有

$$T\le t_z+\Delta+2bm+8N+4b+2RN.$$

直接总幂按两位时 $N=2K,\ T=12K^2$，二次项系数为 $3/4$。两段 $uv=p-1$ 仍按单个指数位时用 $C(i,j)=b-j$，有 $N=4K,\ T=4K(4K-1)$，系数为 1。fallback_total 证明两种总幂值相等，其他子程序若需要中间 $a^u$ 仍要另算。

[Limit](../../research/uniform/lean/RaceTurnLimit.lean)、Turn.compiled 给出一项充分的超时条件。在定理指定的全部回退素数上，若 $b\ge65536$ 时每个成功字可给出 $\Delta+2bm\le b^2/32$ 的上述轨迹，就有任意大的可达素数使 Pays 失败，且至少 $31/32$ 的成功字在编译验证器给足 $V$、编译制证器给足 $U$ 时均未停机。证明使用 $32U<31(12K^2-8b-4b-2Rb-b^2/32)$ 的整数取整版本。只需成功字费用就已超限。

以 $b=131072$ 说明必要额度，$K=32766,\ R=118,\ U\le11454294698$。若 $t_z+1<V$，由 forced 得下表。未断言该族恰在此位长存在。

| 链 | $T$ | $8N+4b+2RN$ | $\Delta+2bm$ 必须大于 | $\Delta=0$ 时至少漏掉 |
| --- | ---: | ---: | ---: | ---: |
| 直接总幂每两位 | 12883329072 | 16514096 | 1412520279 | 5389 |
| 两段幂每一位 | 17177641032 | 32503904 | 5690842431 | 21709 |

这里没有排除两段幂也每两位融合、三位以上融合、大幅变高、跨栈编码、短字路径或独立制证算法。Lucas 共享幂中的两次肢约化与两个指数位的融合也需区分。E0a 可复用 Order.sound、loss、rolling_eq，E3 可把 153 和定长拒绝作为回归测试，F 可复用逐栈计费和低损失排程的反例条件。接入时要提供实际控制表与存放关系。下一步优先处理两段幂在后半链的换元界以及完整接收入口的单次读入调度。

### 云端复核与续算

起点 R0306，上一轮依赖 R0307。本轮提交用 git log -1 -- lean/RaceTurnLag.lean 定位。前轮 56 项摘要和 checkpoints/start 已检查。下列命令从本轮云端目录运行。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceTurnRoots RaceTurnProfile RaceTurnMass RaceTurnMeter RaceTurnShift RaceTurnTrace RaceTurnSum RaceTurnTargets RaceTurnLimit RaceTurnRace RaceTurnOrder RaceTurnScan RaceTurnMake RaceTurnProtocol RaceTurnEmit RaceTurnReceive RaceTurnLink RaceTurnLag RaceTurnAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 的 19 个模块独立严格重编、内核重放完成，51 项公理检查只见 propext、Classical.choice、Quot.sound。云端 ${WORKDIR}/checkpoints/strict.sha256 共 76 项复核通过，日志保留在 logs/。尚无满足冻结时限的完整机器对。

## 2026-12-13 · 第十四轮，窗口位置、完整展开的代价和按间距回看证书

本轮回答两个问题。直接总幂每三位才给出一个端点，已有方法还能迫使机器超时吗？独立阶证书能否把分块长度降到 1 并免除命中后补算？前者取决于中间存储，后者可以通过顺序写记录实现，仍有具体的存储代价。下面的结论均未假设快速分支有正的自然密度。

### 任意窗口位置的必要费用

[Window](../../research/uniform/lean/RaceStrideWindow.lean) 给出可执行的总幂递推。令 $b=p.\mathrm{size}, e_i=\lfloor(p-1)/2^{b-1-i}\rfloor$，从 $a$ 开始，下一块宽 $w$ 时取 $x^{2^w}a^{e_{i+w}\bmod 2^w}$。最后不足整块时截短。fullPower 证明结果为 $a^{p-1}$。这只给出算术端点，仍需给出算术到位指令的实现。

[Power](../../research/uniform/lean/RaceStridePower.lean) 与 [Ledger](../../research/uniform/lean/RaceStrideLedger.lean) 沿用第十三轮回退素数族、Step.Uniform 字分布与 Turn.Trace 存储假设。位置 $d_i$ 严格递增，$d_N+4\le b$。对任意 $i<j$，前向次数及模 $p-1$ 换元给出分值 $\max(b-d_j,d_i)$。前驱模 8 等于 4，且 $b-1-d_j\ge3$，所以换元后的两个指数模 8 分别为 4 和 0。将上一轮按阶段序号的差额改按 $2(d_j-d_i)$ 收费，每栈的差额分别望远镜求和，允许非等宽。对同一批至少占成功字 $31/32$ 的路径有

$$T=2\sum_{i=1}^N\max(d_N-d_i,d_i)\le t_z+\Delta+2bM+8b+4NR,\qquad R=6\mathrm{size}(b)+10.$$

$M$ 为未保存的端点数，$\Delta$ 为各栈相邻选用时的高度绝对变差之和。每次在一栈的固定底区之上读出整个字，低位在顶，模 $p$ 为指定端点乘以对应位置至多 $b+1$ 个非零系数之一。位置表和系数集合对固定输入预先确定，选哪一栈、系数、时刻和省略可随字改变。两个栈的重叠时段不会重复收费。

[Period](../../research/uniform/lean/RaceStridePeriod.lean) 证明当 $N=2k,\ d_k=m,\ d_{k+i}=m+d_i$ 时，精确有 $T=6mk$。这是因为前后两半相同序号的贡献之和为 $6m$。固定宽度取 $k=\lfloor(b-4)/(2w)\rfloor$，则 $T=6wk^2$，固定 $w$ 的主项系数为 $3/(2w)$。下面列出 $b=131072$、$\Delta=M=0$ 时减掉 $8b+4NR$ 后的必要步数。该位长是参数演算，不声称这族素数覆盖每个位长。

| 直接总幂窗口 | 主项系数 | 此条件下的必要步数 |
| ---: | ---: | ---: |
| 1 | 1.5 | 25705318264 |
| 2 | 0.75 | 12852134844 |
| 3 | 0.50 | 8567216736 |
| 4 | 0.375 | 6425150408 |
| 6 | 0.25 | 4283084080 |

单位宽度的 1.5 使用直接总幂的反向次数界，第十三轮系数 1 适用于两段幂逐位，假设不同。冻结比较上界 $U\le11454294698$。低于这个数的下界不说明有可用余量。

### 两种具体三位实现的超时证明

- [Barrier](../../research/uniform/lean/RaceStrideBarrier.lean) 令 $K=\lfloor(b-4)/12\rfloor$。若每六位依次保留第 2、3、6 位端点，窗口序列为 2、1、3 循环，即每两个三位块多保留一个端点。此时 $T=108K^2$，主项系数回到 $3/4$。当各成功字 $\Delta+2bM\le b^2/64$ 时，Stride.compiled 给出超时结论。
- [Peak](../../research/uniform/lean/RaceStridePeak.lean) 和 [Raw](../../research/uniform/lean/RaceStrideRaw.lean) 针对先展开整数八次幂再约化的实现。前 $4K$ 个三位块按相邻两块分组，组首末两栈合计长度均不超过 $3b$，每个块在组内某时刻两栈合计长度至少达到该块输入代表 $x$ 的整数八次幂位长。这里允许两栈分摊，无需固定端点布局。由 Step.interval，栈高从低点升到高点再降下的总步数至少为两倍峰值减去两端高度之和。且 $\mathrm{size}(x^8)\ge8(\mathrm{size}(x)-1)$。把相邻两块代表虚拟编码为最短二进制字，取空公共后缀，用 Turn.distance 得两者较大的位长至少为对应分值减 $R$。只向每组取一个较大峰值，跨组求和得到

$$288K^2\le t_z+2K(6b+112+16R).$$

在 $b=131072$，这个必要步数为 17133035584。Stride.rawCompiled 与上一个超时定理都针对满足各自存储前提的重放计划。在定理指定的全部回退素数上满足前提，就有任意大的可达素数使 Pays 失败，至少 $31/32$ 的成功字在验证燃料 $V$ 和制证燃料 $U$ 下均未停机。这里用的是真实路径下界。没有排除边生成边约化、不同的高驻留实现、压缩表示、两段幂融合或完全不同的制证算法。

### 按固定间距回看阶证书

[History](../../research/uniform/lean/RaceStrideHistory.lean)、[Issue](../../research/uniform/lean/RaceStrideIssue.lean) 对 $D>0,\ j=lD$，从 $X_0=a^r$ 逐步产生 $X_D,\ldots,X_j$，每个端点入栈，最新在顶。照旧排除 $X_j=1$。以后从 $X_j$ 起每次推进 $D$ 层，最后一步截短。检测到下一端点为一时，栈顶仍是当前左端 $X_{j+k}$，向下第 $l$ 项（从 0 起算）正是 $X_k$。Ready 不变量跟踪最近 $l+1$ 项，extract 证明返回通用扫描的同一证书。成功时记录数精确为 $l+1+k/D$，至多 $l+1+\lfloor(s-1)/D\rfloor$。$D$ 不整除 $j$ 时保留第十三轮通用补幂路径。没有要求把未知余因子分解。

[Chain](../../research/uniform/lean/RaceStrideChain.lean) 的 fast 对最高位直接赋值，power 将块内的 $q^D$ 次幂改为连续 $D$ 次 $q$ 次幂。于是可以只改变保存和测试间距。对稀疏 $q=1031$，一次需要 10 次平方和 3 次另乘。大块指数的二进制密度随 $q$ 改变，不主张拆开对任意 $q$ 都更快。[Bridge](../../research/uniform/lean/RaceStrideBridge.lean) 的 produce_eq 和 verify_eq 保证每个输入与随机字的输出、验证器对任意证书的布尔判定都与第十三轮一致。于是所有素数仍有成功字，任意接受证书保证素性和长度界，$b\ge36$ 时保留失败率上界 $1/(8b)$。未增加快速选择器的自然覆盖率。

[Read](../../research/uniform/lean/RaceStrideRead.lean)、[Write](../../research/uniform/lean/RaceStrideWrite.lean) 给出两段冻结指令。每个记录位 $d$ 编为 $0,d$，末尾标记 1。B 栈恰含反序新字时，六状态写入示例经 $3b+2$ 步在 A 栈原内容上方追加一项，B 为空，交给出口地址。八状态取出程序从 A 的历史记录和 B 的 $l$ 个零、随机带及输出为空的状态出发，精确经 $l(2b+2)+3b+3$ 步跳过 $l$ 条、输出下一条并停机。少一步为 none。emitted 将这一结论和 produce 的真实记录表、输出证书、验证判定连接。两段均有入口要求，写入示例的出口地址为占位停机。并未免费提供反序新字、算术所需副本、一元计数栈或指令间调度。

[Audit](../../research/uniform/lean/RaceStrideAudit.lean) 沿用 1053 位样例，底数 2，在最后一块变一。算术列采用跳过最高位的二进制幂链，另乘不含平方。新方案完整制证链由一次 2026 次幂及 104 次 1031 次幂组成，验证为 $35+D$ 次 1031 次幂。记录列为在上述入口条件下逐项调用的费用和。

| 方案 | 制证平方 / 另乘 | 验证平方 / 另乘 | 记录条数 | 写入步数 | 取出含停机 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 第十二轮原始重放 | 1051 / 536 | 1051 / 536 | — | — | — |
| $D=1$ | 1050 / 319 | 360 / 108 | 104 | 328744 | 76942 |
| $D=5$ | 1050 / 319 | 400 / 120 | 21 | 66381 | 17918 |
| $D=7$ | 1050 / 319 | 420 / 126 | 15 | 47415 | 13702 |
| $D=35$ | 1050 / 319 | 700 / 210 | 3 | 9483 | 5270 |

第十三轮 $D=1,5$ 的制证平方数分别为 1380 和 1350，故本轮分别少 330 和 300 次。$D=35$ 的旧滚动方案只需相邻两项，此处列出的是统一记录程序。所有新行均用 130 位随机字、1053 位证书。不能把主幂链计数与记录步数相加。$D=1$ 若随位长增长而记录线性多个端点，读写本身就可能进入二次主项。

- 素数成功的制证要计完整调度、算术、记录写入、取出及输出。验证要重新选择参数、检查范围与两行筛、认证 $q$、验两段幂。定长接收仍可参考上轮 $4b+2$ 的条件接口。
- 失败可能付出整段扫描和已写记录，无成功取出。仍需计失败停机，逐字上下界尚缺。等长随机字下，若成功与失败的逐字上界分别为 $C_s,C_f$，则 $G\le C_s+C_f/(8b-1)$。
- 合数不能制证成功。最迟拒绝需保留末块失败与旧回退的费用。非法长度可在上轮接收入口用 $4\min(b,|c|)+3$ 步拒绝，等长非法字可进入最后一段幂检查。153 的反例仍被拒绝。
- E0a 可使用产证和独立验阶等价式，E3 可用非法字和末端失败测试，F 可用任意位置账本与峰值下界。GCD、因子选择和认证、模乘、约化、双栈布局转换、所有分支退出及完整回退未取得统一的逐指令上界。欧拉函数差值路线仍缺廉价证明大量不同单位的办法。

### 云端复核与续算

起点和直接依赖为 R0308。本轮提交可用 git log -1 -- lean/RaceStrideBridge.lean 定位。独立重编会话 race-stride-1213 逐模块记录 logs/run 与 checkpoints/*.step。恢复时先核实会话已结束、校验已有分片，再从下列顺序第一个未完成的模块续跑。全量复核命令从本轮目录启动。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceStridePower RaceStrideLedger RaceStridePeriod RaceStrideBarrier RaceStridePeak RaceStrideRaw RaceStrideWindow RaceStrideHistory RaceStrideIssue RaceStrideRead RaceStrideWrite RaceStrideChain RaceStrideBridge RaceStrideAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

云端 CLI 检出版本 R0047。Lean 4.36.0 下 14 个模块严格重编并由 leanchecker 内核重放，51 项公理审计只见 propext、Classical.choice、Quot.sound。${WORKDIR}/checkpoints/strict.sha256 共 56 项通过校验，日志留在 logs/。

## 2026-12-13 · 第十五轮，三位流式递推和跨模数终检

以本地第十四轮 `R0309` 为直接依赖，接手时主仓为 `R0310`。本轮提交由 `git log -1 -- lean/RaceStreamBridge.lean` 定位。协作接口按 R0180 阅读。以下两条机器结论的前提不同，不能将第一条的扫描下界套给 Parallel.run。

### 把修正项放入八次幂递推

[Lane](../../research/uniform/lean/RaceStreamLane.lean)、[Power](../../research/uniform/lean/RaceStreamPower.lean) 和 [Bridge](../../research/uniform/lean/RaceStreamBridge.lean) 实现了逐位递推。三位指数块为 $c$，先取 $M=a^c$。从最高位到最低位读余数 $x$，读过的前缀为 $u$，九个槽保存 $M u^j$ 的规范余数，$0≤j≤8$。下一位 $d$ 到来时，第 $j$ 个新槽为

$$
\sum_{k=0}^j {j\choose k}2^k d^{j-k}(M u^k\bmod n)\pmod n.
$$

正模数下，每个未约化的槽和严格小于 $6561n$，最多 $b+13$ 位，末槽直接得到 $a^c x^8$。旧展开法对于满宽 $x$ 需要接近 $8b$ 位的单个整数。新界只约束单槽，旧行和新行共存时最多有两组九个槽。每个输入位有 45 个求和项，系数只取决于位置和当前位。若逐位搬运整行，单个窗口的搬运就会超限。尚无低费用的双栈调度。

`pow3` 对任意模数与原幂相同，模数为零时直接回到环幂。独立阶验证器 `Stream.verify` 对任意输入与证书和 `History.verifyLog` 相同，短字分支换用新幂，回退保持原实现。制证仍用 `History.produce`，成功字、失败率、证书长度、合数零误收和非法字判定不变。没有扩大快速覆盖率。

### 单独做八次幂时的通信限制

[Delta](../../research/uniform/lean/RaceStreamDelta.lean)、[Split](../../research/uniform/lean/RaceStreamSplit.lean)、[Mass](../../research/uniform/lean/RaceStreamMass.lean)、[Digits](../../research/uniform/lean/RaceStreamDigits.lean)、[Sweep](../../research/uniform/lean/RaceStreamSweep.lean)、[Limit](../../research/uniform/lean/RaceStreamLimit.lean) 证明如下条件性结论。

- 对前 $\lfloor b/18\rfloor$ 个三位窗口，输入为 $x=a^{\mathrm{top}(p-1,3i)}$。将 $x$ 的规范余数按低 $\lfloor b/3\rfloor$ 位与剩余高位拆分。每趟在真实执行中一栈净减少至少 $b$ 位，另一个净增加至少 $b$ 位。各趟、各窗口在同一条路径上有序且不重叠。
- 设 $s>0$，$q=\lfloor b/(12s)\rfloor$。若某窗口最多用 $q$ 趟，它的独立八次幂必须能用一个至多 $sq$ 位的记录 $t$ 分解成 $L_{i,t}(\mathrm{lo})+R_{i,t}(\mathrm{hi})$。左右函数可以随素数和窗口改变。所有共享信息包括进位、停止位置、控制状态与旁路信息都要计入记录。允许根据成功字任选记录，无需所有输入都能分解。这个分解是模型前提，不能从栈高变化直接推得。
- 固定记录后，两个不同低段对应同一高段，作差得到七次多项式，首项系数为 $8(a-b)$，最多七个根。每个高段留一项，其余按有序低段对计数。再按前缀幂原像、所有记录、所有早期窗口取并集，至多损失全部叶的 $1/64$。
- 在前轮的无界回退素数族和 Step.Uniform 条件下，至少 $31/32$ 的成功字各自满足 $T≥2b\lfloor b/18\rfloor(q+1)≥b^3/(114s)$。从 $b≥65536$ 且 $b≥72s$ 起，七趟下界已经超过两项燃料。Stream.compiled 给出任意大位数上的两次冻结 run 返回 none 及 Pays 失败。它不要求显式写回平方或四次幂。
- $b=131072$ 时，第十四轮三位常规落栈模型在无损失时给出 8,567,216,736 步。这里 $s=64$ 的整趟扫描模型给出 326,382,649,344 步，$s=1024$ 给出 20,995,375,104 步。前提不同。融合底数修正、保留额外工作区或只移动局部位段的实现须重新证明适用性。

### 不对齐周期的跨模数出口

[Orbit](../../research/uniform/lean/RaceStreamOrbit.lean)、[Gate](../../research/uniform/lean/RaceStreamGate.lean)、[Supply](../../research/uniform/lean/RaceStreamSupply.lean) 从每个 $h\in S$ 的 `Restricts n h` 和 $n^2\equiv1\pmod h$ 出发。若 $n=pq$ 且 $p$ 是素因子、$q>1$，则 $p$ 在模 $h$ 下只能是 1 或 $n$。由互素性消去 $p$ 后，$p,q$ 至少一个同余于 1，另一个也必在模 $\gcd(h,n-1)$ 下同余于 1。因而

$$
W=\mathop{\rm lcm}_{h\in S}\{h\gcd(h,n-1)\}\mid(p-1)(q-1),\qquad n+1=kW+p+q,\quad k≥1.
$$

不需要不同 $h$ 的符号一致，也不要求模数两两互素。可以用 combine 按任意批次取最小公倍数。$W≥n$ 时直接结束。更小的 $W$ 可选固定 $m>0,r≥0$。先要求 $n<(r+1)W+3$，故只需考虑 $1≤k≤r$。若模 $m$ 下没有 $xy=n$ 且 $x+y+kW=n+1$ 的候选，即可判素。Gate.check 使用自然数截断减法，Carry.pass 直接比较同余式。超出 $n+1$ 的候选可能使两者不同，两种接受分别证明安全。

[Carry](../../research/uniform/lean/RaceStreamCarry.lean)、[Machine](../../research/uniform/lean/RaceStreamMachine.lean) 和 [Bridge](../../research/uniform/lean/RaceStreamBridge.lean) 实现后一种终检。固定 $m,r$，用有界进位及三个模 $m$ 余数。有限控制表有 $3(r+5)m^3+2$ 个地址，小模枚举由制表完成。A、B 栈仅含低位在顶、补零到等长 $B$ 的 $n,W$，随机带和输出为空。两种模式、真假出口均精确花 $2B+2$ 步含停机，少一步返回 none。$B=131072$ 时为 262,146 步。若 $W$ 更宽则须按实际宽度收费。此处未假定 Parallel.run 已经提供这个布局。

- [Audit](../../research/uniform/lean/RaceStreamAudit.lean) 中 $n=2659$，$S=\{2,3,5,7\}$，$W=1260$。在局部证据成立的前提下，$m=11$ 时 $r=2$ 可判素，$r=1$ 不能。对 $49$ 及 $S=\{2,3\}$ 的 $W=36$ 正确拒绝，伪造 $W=57$ 则终检单独返回真。不能让证书直接指定未经核实的 $W$。
- 固定模数库的 $M=\operatorname{lcm} S$ 满足 $W\mid M^2$。fixedCap 给出覆盖上限 $n<(r+1)M^2+3$。fixed 另构造任意大的 $p^2$，其中 $p\equiv1\pmod M$，全部局部条件仍真。若只靠本出口且 $r$ 固定，必须允许模数增长。取 $h=n+1$ 有数学供给，未给出固定槽数下的低费用生成办法。
- 逐路径接法为 `Parallel.accepted → Restriction`，另验二周期，再聚合 $W$ 并调用 wired。云上用协作提交原文的 period、Orbit、Restricts 三个定义验证了类型兼容。用 Shift.exactness 实例化 answerAt 还需在每条活跃路径验证上游布尔值和素数覆盖。未整库联编，未接成 Shift.Answer 或 Coin.solve。
- 对制证和成功验证，已装好栈的末段各收 $2B+2$。合数漏筛和失败若到达此段，费用相同。提前退出只计实际走过的路径。每次重试需重新计前端、参数、证据生成、认证、GCD、最小公倍数、装载及所到出口。若进入 Coin 后续逻辑，需把这里的停机改接后继并重新核算。非法长度仍由上游接收器处理，当前终检不检查栈长。尚未证明整机的素数活跃路径上界或合数最迟拒绝界。E0a 可利用局部供给条件，E3 可复用伪造宽度反例，F 可复用分段计时。

### 云端验证和续算

沿用第十四轮环境变量，将 LEAN_PATH 开头改为 `$PWD/released:${WORKDIR}/released:`，随后接原来的 race-turn-1213 及后续路径。每次严格编译完成后用 sha256sum 记录源码和 olean，原子改名为 checkpoints/模块名.step。会话 race-stream-1213 在内核重放前重读所有 step，逐模块写入 verified，再合并为 strict.sha256。续算先确认会话结束并复核已有摘要，修改依赖后须连同下游一起重编。

~~~sh
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceStreamDelta RaceStreamSplit RaceStreamMass RaceStreamDigits RaceStreamSweep RaceStreamLimit RaceStreamLane RaceStreamPower RaceStreamOrbit RaceStreamGate RaceStreamSupply RaceStreamCarry RaceStreamMachine RaceStreamBridge RaceStreamAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 下 15 个模块严格编译、内核重放通过，60 项公理审计只见 propext、Classical.choice、Quot.sound。两端 15 份源码摘要一致。云端 `${WORKDIR}/checkpoints/strict.sha256` 的 60 项复核通过，完整日志保留在同目录树的 logs/ 下。

## 2026-12-13 · 第十六轮，高周期位长判据、双侧证书与完整卷积的成本限制

从第十五轮 `R0126` 接续，联编 Lucas 第十九轮 `R0311` 及协作版 `R0180`。本轮提交可用 `git log -1 -- lean/RaceCreditCoin.lean` 定位。以下定理位于 `BitRace.OrbitEnd.Credit`。

### 高周期与不构造大整数的终检

[Lift](../../research/uniform/lean/RaceCreditLift.lean)、[Packet](../../research/uniform/lean/RaceCreditPacket.lean)、[Sum](../../research/uniform/lean/RaceCreditSum.lean)、[Select](../../research/uniform/lean/RaceCreditSelect.lean) 允许取任意正整数 $d$，每个选中模数 $h$ 要有 Restricts 和 $n^{2d}\equiv1\pmod h$。若 $n=pq$ 且 $p$ 为素数、$q>1$，将 $p\equiv n^i$ 升到 $d$ 次幂。按 $i$ 的奇偶，在该模数下必有 $p^d$ 或 $q^d$ 为一。两者在模 $\gcd(h,n^d-1)$ 下均为一。于是

$$
h\gcd(h,n^d-1)\mid T=(p^d-1)(q^d-1),\qquad 0<T<n^d.
$$

不同 $h$ 不需要对齐指数。使用严格升序的素模数，令 $k=\lfloor\log_2 h\rfloor$。普通项给 $k$ 份贡献。若还验证 $n^d\equiv1\pmod h$，则 $h^2\mid T$，给 $2k$ 份。此时次高位为一还能多给一份，因为 $2h≥3\cdot2^k$ 蕴含 $h^2≥2^{2k+1}$。互素性保证 $2^{\text{总份数}}≤T$，所以总份数达到 $bd$ 即可排除合数，$b=n.\mathrm{size}$。这是充分条件，向下取整可能丢失本可接受的输入。select 只计算模 $h$ 的幂，终检不求完整的 $W$、乘积或 $n^d$。升序、素性、互素和局部证据都要由上游保证。batch 允许按升序分批，prefixSafe 允许达到门槛就停止供给。

[Examples](../../research/uniform/lean/RaceCreditExamples.lean) 中 821 在所选表上 $d=1,9$ 都达标。更有区分度的输入为 6997，模数为 19、37、181、541、937、1279、2677、3637、6373。模 19 的阶恰为 9。在 $d=1,3,9$ 下分别取得 0/13、34/39、124/117 份。仅最后一行达标。这里核验了门槛及模幂，尚未给出这九份实际局部证据。合数 49 的合法表 [2,3] 得 5/6，故拒绝。重复 2 可虚增至 7，gate 会拒绝重复项。

### 短阶证书和 Lucas 迹共同判素

[Trace](../../research/uniform/lean/RaceCreditTrace.lean)、[Mix](../../research/uniform/lean/RaceCreditMix.lean)、[Bundle](../../research/uniform/lean/RaceCreditBundle.lean) 给出可执行的 verify。取 $F=q^{j+1}\mid n-1$，$q$ 为素数。验证 $x^{q^j}\ne1$ 及 $(x^{q^j})^q=1$ 后，Solo.witness 和 Solo.force 产生某个素因子 $p$ 满足 $F\mid p-1$。对应余因子也为 1 模 $F$，故可以把 $F$ 作为双计项。只使用一个这样的存在性结论，不能把可能来自不同素因子的两份阶证据直接相乘。

对奇素数 $h\mid n+1$，检查 $a>2$、$\gcd(a-2,n)=1$ 和 Lucas 迹 $V_h(a)=2\bmod n$。在每个素因子的代数闭包中，互逆两根之和为 $a$，有根的阶恰为 $h$。Frobenius 将根送到自身或其逆，因此每个素因子均同余于 $±1$，得到 Restricts。与 $F$ 互素的这些项可以叠加。下列两例均直接由 verify 和 sound 推出素性，没有将目标数的素性用作前提。

| $n$ | $(q,j,x)$ | $(h,a)$ | 阶证据贡献 | 迹贡献 | 所需 |
| ---: | --- | --- | ---: | ---: | ---: |
| 1033 | (2,2,802) | (47,12) | 6 | 5 | 11 |
| 39367 | (3,2,17513) | (7,17267)、(37,2021) | 9 | 7 | 16 |

两例都超过 $F^3$。第二例 $F=27$ 的次高位再贡献一份，恰好达标。有限样例不保证存在无界的新增覆盖族，也没有把寻找 $x,a$ 的费用忽略在整机外。

### 真实双栈程序与计时

[Meter](../../research/uniform/lean/RaceCreditMeter.lean)、[Machine](../../research/uniform/lean/RaceCreditMachine.lean)、[Load](../../research/uniform/lean/RaceCreditLoad.lean)、[Push](../../research/uniform/lean/RaceCreditPush.lean)、[Finish](../../research/uniform/lean/RaceCreditFinish.lean)、[Bridge](../../research/uniform/lean/RaceCreditBridge.lean) 使用冻结 loop。扫描器有 $d+4$ 个地址，带记录读取器共 $d+15$ 个地址。$d$ 在制表时固定。A 初始为空，B 从栈顶依次为逆序的内部记录、终止位 1 和恰好 $b$ 位的输入副本。每条记录省略最高位，保存起始位、双计标志、次高位和带标记的其余位。随机带、输出为空。只有经过上游核验的内部布局可直接进入，不向外来证书开放此入口。

- 每条记录精确花 $3k+2+\text{额外份数}$ 步，整表另收一次终止位读取。之后 A 栈一位表示一份或两份，B 栈一位消耗 $d$ 份。早停只影响后半段，未省略整表读取。扫描含读空及停机至多 $(d+1)b+2$ 步。若恰在最后一项达标且该项模数不超过 $n$，trimmed 给出含读取的 $(6d+11)b+3$ 步上界。
- 上轮在完整 $W$ 已装栈的前提下固定收 $2B+2$ 步。新方案在 $d=1$ 时扫描段上界为 $2b+2$，另有上述内部记录费用。两种方案的上游代价不同，不据此声称整机加速。

| 输入、$d$ | 总份数 | A 位数 | 记录费用 | 扫描含停机 | 总步数含终止位 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1033，1 | 11 | 8 | 28 | 21 | 50 |
| 39367，1 | 16 | 12 | 40 | 30 | 71 |
| 6997，9 | 124 | 79 | 253 | 87 | 341 |
| 49，1 | 5 | 3 | 11 | 11 | 23 |

### 独占整次卷积的必要成本

[Price](../../research/uniform/lean/RaceCreditPrice.lean)、[Limit](../../research/uniform/lean/RaceCreditLimit.lean)、[Replay](../../research/uniform/lean/RaceCreditReplay.lean) 和 [Window](../../research/uniform/lean/RaceCreditWindow.lean) 在同一条路径上用 Schedule 逐次记录不重叠的完整调用。原程序每次收
$$(N+2)\bigl(4(h(3K+1)+K+3)N+4\bigr).$$
由 $N≥2$、$KN≥b$ 及每项贡献不超过 $h$，若有 $C$ 份贡献各自所属的模数独占一次完整调用，总耗时 $t≥48bC$。若块宽至多 $K$，还满足 $Kt≥12b^2C$。当全部 $bd$ 份都如此获得，分别推出 $48db^2$ 和 $12db^3/K$ 的下界。compiled 在第十二至十四轮的任意大回退素数上，对满足该排程和 Step.Uniform 的重放计划证明所有成功字在两项燃料下都未停机，且 Pays 失败。

在 Coin.cap 的 $16b^2/25$ 预算内，上述独占调用至多贡献 $\min(\lfloor b/75\rfloor,\lfloor4K/75\rfloor)$ 份。$b=131072,K=16384$ 时至多 873 份，$d=1$ 仍缺至少 130199 份。全量独占调用的固定块宽下界为 1,649,267,441,664 步。这个结论没有排除少数全宽辅助调用、局部小模算术、阶证书、专用 Lucas 迹实现及跨模数共享计算。

### 协作接口和未收口的路径

[Window](../../research/uniform/lean/RaceCreditWindow.lean) 直接导入 LucasWindow，packet 从真实 passes 和 vote 经 restricted 加上周期检查得到 Packet.Valid，charge 把允许分支的 ticks 接到 Schedule。originalPrice 与 Parallel.price 定义相等。[Coin](../../research/uniform/lean/RaceCreditCoin.lean) 导入 BitRace.CoinRace，originalCap 与 Coin.cap 定义相等。Proposal 支持混合证书和已认证轨道表两种选项。若真实引擎满足 Routes，则 answer 给出 Shift.Answer，solve 调用 Coin.solve，还需素数 Cap 和漏筛合数 Fallback。没有构造满足全部条件的引擎。

- 素数成功制证及验证均需计算证据来源、算术检查、入栈、分流和停机，末段计时仅覆盖已认证记录到出口。制证还要支付寻找候选及复制证书的费用。
- 素数失败或贡献不足必须保留回退路径及重试费用，未经证明不能把未达标当作合数。若改为连接后继，需要重算停机处的指令。
- 合数可在最后一个局部检查或计数门槛失败，漏筛后仍要核算完整回退。重复项、错序、非单位迹和错误阶见回归。外部编码的范围检查、限长和异常退出仍由接收器承担。
- 下一步优先研究低成本供给和跨模数共享。可将短阶根交给 E0a，迹及付费交接交给 Lucas，重复计数和回退样例交给 E3。尚未合并或公开推送协作仓库。

### 复跑记录

使用前轮同一云端 CLI、GOLDBACH_SITE 和 prepare 命令，logs/live 与前轮相同。下列命令从本轮目录启动，复用锁定依赖。前三组重放会话为 race-credit-1213-0 至 -2，最后两模块用 -3，日志为 logs/replay0 至 replay3。断点恢复时核对会话结束，在 verify 下重读对应的 checkpoints/*.step 与 *.verified，修改依赖时同步重编下游。

~~~sh
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH LEAN_NUM_THREADS=3
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceCreditLift RaceCreditPacket RaceCreditSum RaceCreditSelect RaceCreditMeter RaceCreditMachine RaceCreditLoad RaceCreditPush RaceCreditFinish RaceCreditPrice RaceCreditLimit RaceCreditReplay RaceCreditTrace RaceCreditMix RaceCreditBundle RaceCreditExamples RaceCreditBridge RaceCreditAudit RaceCreditWindow RaceCreditCoin
do
  if [ "$m" = RaceCreditWindow ]; then
  fi
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

[Audit](../../research/uniform/lean/RaceCreditAudit.lean) 与 Coin 合计 84 项公理审计，无额外公理。Lean 4.36.0 严格编译、20 个模块内核重放通过。20 份源码两端 SHA-256 相同，云端 `${WORKDIR}/checkpoints/strict.sha256` 的 80 项校验通过。所有日志及构建产物保留在独立盘。

## 2026-12-13 · 第十七轮，同一素因子上的双侧阶证书

任务 `L-prime-certificates-faster-uniform-bit-race`。本轮基于本地 R0052，提交前共享主仓已到 R0312。Lean 依赖沿用第十六轮和 Lucas 第十九轮 R0311 的协作版 R0180 接口，未把汇集版各分支当成已联编依赖。下列模块均在 lean/ 下，以 RaceJoint 开头。没有完成冻结题要求的统一机器对。

### 为什么可以少交一项

[CRT](../../research/uniform/lean/RaceJointCRT.lean)、[Gate](../../research/uniform/lean/RaceJointGate.lean)、[Test](../../research/uniform/lean/RaceJointTest.lean) 给出双侧定向和门槛。设 F | n−1、H | n+1、gcd(F,H)=1。Aligned 只要求存在同一个素因子 p | n，使 p ≡ 1 mod F 且 p ≡ ±1 mod H。如果 n 合数，把 p 和 n/p 适当交换得到 x、y，都大于 1。令 M=FH，核验 1<R<M、F | R−1、H | R+1，则 x≥M+1，y=R+jM。若前 k 个 R+iM 均不整除 n，必有 n≥(M+1)(R+kM)。skip 对任意有限 k 成立，实际计分门实现 k=0 或奇数提升后 k=1。R 随证书给出，需验范围和两条同余。F、H、n 都奇时可将 F 换成 2F。

39367 取 F=27、底数 17513。上轮分别只交 7 或只交 37 都未过门槛。本轮 H=37、迹参数 2021、R=406 时直接有 n≥1000×406 的合数必要条件。H=7、迹参数 17267、R=55 时，提升后 M=378，39367 mod 55=42，合数须满足 n≥379×433。这里实际只计 (2×27×7)² 的保守下界，沿用旧双计记录共 16 分。两条素性证明独立，均未调用对 n 的素性判定。

### 两档共享验证

- [Order](../../research/uniform/lean/RaceJointOrder.lean)、[Signs](../../research/uniform/lean/RaceJointSigns.lean)、[Tree](../../research/uniform/lean/RaceJointTree.lean)、[Verify](../../research/uniform/lean/RaceJointVerify.lean)、[Examples](../../research/uniform/lean/RaceJointExamples.lean) 给出全体素因子的版本。令 V 为 Lucas 迹，验证 V_H(a)=2，H 的分解完整，每个素因子 u 对应 V_(H/u)(a)−2。只验一次差值乘积与 n 互素即可保证每个 p | n 上根的阶恰为 H，符号在整个 H 上一致。不能把互素改成非零，例如模 899 时 a=34、H=15，两个差值的乘积为 696，与 899 的最大公因数为 29。树的输出指数与因子表独立核对。对 39367，F 降到 3、底数 22066，H=259、a=50、R=517 时得到 18 分，旧两项分开计分不足。
- [Support](../../research/uniform/lean/RaceJointSupport.lean)、[Mask](../../research/uniform/lean/RaceJointMask.lean)、[Certificate](../../research/uniform/lean/RaceJointCertificate.lean) 给出只需同一素因子的版本。F、H 都可有多个素因子及重数。先验 x^F=1、V_H(a)=2，取 D 为所有不同素因子对应的 x^(F/u)−1 与 V_(H/v)(a)−2 的合并乘积。若每个 p | n 都整除 D，则 n | D^k 对每个 n<2^k 成立，证明按 k 归纳，每次除去一个素因子。故令 b=n.size，对 D 连续平方 (b−1).size 次，结果非零即可提取同一个 p 同时支持两侧的全部阶。无需对 D 与 n 求最大公因数，仍须验证因子表、F 与 H 互素、余数和所有算术条件。此版本不输出每个素因子上的 Restricts，不能直接用于要求全体素因子的累计规则。素数输入下检查可分，合数上必须保证对齐。

### 共享代价和算术张量几何

[Schedule](../../research/uniform/lean/RaceJointSchedule.lean) 检查 [259,37,7] 的分叉事件表。采用相同的相邻迹递推，初始 (a,a²−2) 算一次平方，每个单向边两次乘法，左右分叉合用交叉积共三次。三个指数独立计算为 33 次，共用前缀为 25 次，原只验 37 和 7 是 16 次。统计含平方，未计批量差值乘积、模约化和重排。先走右支时输出顺序为 [7,37,259]，必须按指数对应，不能直接送给要求 [259,37,7] 的接收器。保存待处理分支输入的峰值由两对降至一对。按每对两个 b 位数、每次整对保存和恢复的假设，两种次序的读写合计都是 8b 位。未计当前工作区和结果，事件表不代表已编译双栈程序。

[OpenAI 的 Arithmetic tensor geometry 第 219–283 行](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L283) 启发我们分开统计中间值复用的位置和存取量。文中的平面谱泛函针对共享指标张量，双误差结论要求二进制分母、二次幂整除误差和范数控制。逐份渐近推论另有比值趋零等前提。当前没有把一般奇模数运算和双栈控制译成满足这些条件的张量限制，也没有证明线长与步数之间的对应。以上具体数字来自本地定义的树和云端 Lean 核验，未套用论文下界。

### 实例、制证和时间

[Finish](../../research/uniform/lean/RaceJointFinish.lean)、[Run](../../research/uniform/lean/RaceJointRun.lean)、[Seeds](../../research/uniform/lean/RaceJointSeeds.lean) 接回 Credit.program，d=1 共 16 个地址。terminal 从已核验的内部记录和 n.bits 到停机，精确给出足量燃料及少一步为 none。若贡献不足，返回假只代表本证书未过。接回退时仍需改接停机指令并另计费用。

| n | F | H | 额外平方 | 从内部记录到停机 |
|---|---:|---:|---:|---:|
| 39367 | 27 | 7 | 4 | 57 |
| 39367 | 3 | 259 | 4 | 95 |
| 39367 | 54 | 259 | 4 | 119 |
| 604462909855043753607169 | 24461180928 | 259 | 7 | 421 |

80 位实例 F=2^25×3^6、H=7×37、R=6310984679425。给定这些数据和树，issue 从空见证及种子 11、5 计算 11^((n−1)/F) 和 V_((n+1)/H)(5)，得到 87972146940575849463310 和 106219499826540945323278。Lean 核验生成结果、84 分门槛和素性。终检步数不含生成、降阶、额外平方、外部解码及准备内部记录的费用。

[Retry](../../research/uniform/lean/RaceJointRetry.lean)、[Grid](../../research/uniform/lean/RaceJointGrid.lean)、[Capped](../../research/uniform/lean/RaceJointCapped.lean) 在素数且结构和分数已达标时证明两侧命中集合的笛卡尔积分解。该实例左侧 2 至 17 命中 2 个，右侧 3 至 18 命中 6 个，联合为 12/256。独立均匀有放回、先左后右、分别至多 48 和 12 次时，递推模型成功率严格大于 99% 且小于 1。有限预算下设右侧命中率 Y、联合率 P，单次左右费用 A、B，固定开销 C、成功尾费 D、失败尾费 E，每次尝试均费除以成功概率为 8A/Y+8B/3+D+(C+(1−P)E)/P。仅限该模型和该样本，未推出任意素数成功率或冻结题的整机期望费用。

[Coin](../../research/uniform/lean/RaceJointCoin.lean) 将联合判据、旧提案和回退接到 Shift.Answer 与 Coin.solve。还须构造同一引擎，覆盖任意输入的分解和树生成、非法证书限长拒绝、失败重试及合数迟拒。素数路径仍需 Cap，漏筛合数仍需 Fallback。固定 F、H 对两个计分门只给有界分数，欲覆盖无界位长必须使因子随输入增长或另走后端。下一步优先让实际模块在完成两侧降阶时就地累乘 D，核算保留一个待处理对与输出次序调整的费用。Lucas 第二十轮提供的 Good n 9 可用于旧提案，不能代替这里的 Aligned。

### 复跑与断点

独立盘 `${WORKDIR}`。logs/live 与上轮逐字相同。已复核 race-credit-1213/checkpoints/strict.sha256 和 lucas-nineteen-20261213/checkpoints/final.sha256。只上传本轮 Lean 源码。复跑时先核对摘要，重放日志保留在 logs/，最终分组见 replay2 至 replay7。

~~~sh
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH LEAN_NUM_THREADS=3
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceJointCRT RaceJointGate RaceJointTest RaceJointOrder RaceJointSigns RaceJointSupport RaceJointTree RaceJointVerify RaceJointExamples RaceJointMask RaceJointCertificate RaceJointFinish RaceJointRun RaceJointSeeds RaceJointSchedule RaceJointRetry RaceJointGrid RaceJointCapped RaceJointCoin RaceJointAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

[Audit](../../research/uniform/lean/RaceJointAudit.lean) 共 67 项公理检查，只出现 propext、Classical.choice、Quot.sound。Lean 4.36.0 严格编译和内核重放 20 个模块全部通过，两端 20 份输入源码 SHA-256 一致，云端 80 项摘要复核通过。checkpoints/strict.sha256 自身摘要为 `原校验值已省略`。

## 2026-12-13 · 第十八轮，联合降阶直接判零和驻留末乘

任务 `L-prime-certificates-faster-uniform-bit-race`。沿用第十七轮 R0313 的证书格式与 R0052 的计分接口。云端直接导入 Lucas 第十九轮 R0311 的 LucasWatch 和协作版 R0180 的 Mont、Replay。下列源码在 lean/ 下，前缀 RaceInline。重编范围仅为本轮新增模块。

### 为什么可删除全部末尾平方

[Trace](../../research/uniform/lean/RaceInlineTrace.lean)、[Quotient](../../research/uniform/lean/RaceInlineQuotient.lean) 把相邻迹恒等式扩展到任意交换环，用形式二次扩张证明 V_u(V_m(a))=V_(mu)(a)。设 S_0=0、S_1=1、S_(j+2)=z S_(j+1)−S_j+2，则 V_u(z)−2=(z−2) S_u(z)，且 S_u(2)=u²。证明不用除以 z−2，适用于有重素因子的模数。

[Detect](../../research/uniform/lean/RaceInlineDetect.lean)、[Direct](../../research/uniform/lean/RaceInlineDirect.lean) 给出新判据。设 F | n−1、H | n+1，两侧列表乘积分别为 F、H，已经验证 x^F=1 和 V_H(a)=2。把所有降阶差值相乘得 D。若 D 非零，取 D 的加法阶的一个素因子 p，则 p | n，且任何满足 Dz=0 的 z 在模 p 下都是零。

- 负侧若 x^(F/u) 在 p 下退化为一，则几何和消去对应差值，也消去 D，但几何和模 p 等于 u，与 p 不整除 F 矛盾。
- 正侧若 V_(H/u)(a) 在 p 下退化为二，则 S_u 消去对应差值，也消去 D，但它模 p 等于 u²，与 p 不整除 H 矛盾。

因此同一个 p 支持全部条件。noSquares 证明 D 非零与任意有限轮平方后非零等价。80 位可删 7 次，131072 位可删 17 次。若无顶层等式与互素前提，模 9 的 3 仍是反例。这里仍只保证某个 p，逐个素因子上的全体限制需要其他证明。

[Fold](../../research/uniform/lean/RaceInlineFold.lean)、[Verify](../../research/uniform/lean/RaceInlineVerify.lean) 将负侧从第一项开始累乘，正侧按右支优先递归，输出时立刻乘入同一个量，单留顶层迹。peelEq 证明与原输出列表折叠相等，checkEq 和 runEq 对任意证书包括错误布局、任意 n 和两种返回值成立。执行定义没有中间剩余类列表。下述栈机覆盖已装入的差值到判定出口，上游如何边生成边装轨仍需另证。

### 四因子驻留末段

[Layer](../../research/uniform/lean/RaceInlineLayer.lean)、[Relay](../../research/uniform/lean/RaceInlineRelay.lean) 在原四轨列加两条备用轨和最低列标记，列宽 6K+2。三次蒙哥马利乘法复用同一帧。每一段末轮回扫把累积结果和下一因子写成新乘法的两个输入，清累积轨、重装单热点。无单独重排指令。[Observe](../../research/uniform/lean/RaceInlineObserve.lean)、[Stage](../../research/uniform/lean/RaceInlineStage.lean) 在回程同时判断冗余结果 z 是否等于 0 或 n。范围 z<2n，因此这两者恰好覆盖零类。

[Chain](../../research/uniform/lean/RaceInlineChain.lean)、[Fuel](../../research/uniform/lean/RaceInlineFuel.lean)、[Link](../../research/uniform/lean/RaceInlineLink.lean) 将三段接成同一固定控制。R=(2^K)^N，与奇数 n 互素。即使四个差值按普通代表装入，最终代表乘 R³ 同余于四因子乘积，零判定无需转换。要求 N>0、4n≤R、每个输入小于 2n。chain 保留两栈底和外部输入，允许自定义后继。compiled 对已通过布局、分数门槛和两条顶层等式的四因子证书给出真实 loop 公式，验证模式额外读证书尾，有剩余位则拒绝。generator 的末段不再发出新位，调用者须在上游已处理输出。

### 分圆等式的窄帧入口

[Six](../../research/uniform/lean/RaceInlineSix.lean) 处理 6 | F 且 U.dedup=[2,3] 的路径。令 z=x^(F/6)，验证 z²−z+1=0。由 z³=−1 得 z⁶=1，z³−1=−2 可逆，且 (z²−1)(−z−1)=3 可逆。这里 6 与 n 互素。故整个负侧降阶乘积为单位，不必送入末乘。反向证明先由旧判据接受推出素性，才在域上用两个降阶非零条件推出分圆等式。fastEq 证明该分支两种布尔结果都与通用版一致。其他因子表或次序由通用版处理。

[Narrow](../../research/uniform/lean/RaceInlineNarrow.lean)、[End](../../research/uniform/lean/RaceInlineEnd.lean)、[Shortcut](../../research/uniform/lean/RaceInlineShortcut.lean) 用原四轨 Mont.rule 和 LucasWatch.attach，在正侧只有两个不同素因子时完成一趟模乘判零。readySix 核验上游条件，rightPair 识别两个普通代表，narrowCompiled、emitCompiled 给出任意燃料下的两种执行。固定 K 的地址集合有限，没有物化大查表，也未证明符合其他组的特定地址上限。

### 数据与边界

[Cases](../../research/uniform/lean/RaceInlineCases.lean)、[Price](../../research/uniform/lean/RaceInlinePrice.lean) 给出内核回归与精确费用。对相同 K、N 记 W=(24K+12)N²+4N，M=(16K+8)N²+4N。验证末段分别是 3W+2 与 M+2，制证末段各少一步。含读尾与停机，少一步给 none。

| K | N | 四因子制证末段 | 四因子验证末段 | 两因子制证末段 | 两因子验证末段 |
|---:|---:|---:|---:|---:|---:|
| 32 | 3 | 21097 | 21098 | 4693 | 4694 |
| 16384 | 9 | 95554513 | 95554514 | 21234349 | 21234350 |

- 80 位素数 604462909855043753607169 从第十七轮种子 11、5 通过两条路径。窄帧最后两个输入为 478818306916146358555556 和 541741231392420333266278。
- 合数 14299=79×181 取 F=6、x=1762、H=65、a=997、R 的 CRT 余数为 259、正侧因子表 [13,5]。readySix 通过，13509 和 11403 在模 14299 下各自非零，乘积为零。loaded 与 rejected 使用同一 K=32、N=3 的末段程序，在空证书尾上分别接受和拒绝，均 4694 步。该合数特意补齐到相同列数，不声称它可穿过原 Coin 的全套前筛。
- K=16384、N=9 的数据是位宽适用时的公式实例。备用轨较三次裸四轨模乘多 31851468 步。若窄帧上游新增费用小于 74320164 步，整条比较路径才严格获益，见 compareComplete。单独按 LucasSweep 三轨价格算 17 次平方为 270740844 步，仅为可选旧排程的算术对照。没有假定上轮曾经完成了该排程。上轮的 421 步计分仍是独立模块，本轮把分数作为入口条件，未把两次停机直接相加。

[Coin](../../research/uniform/lean/RaceInlineCoin.lean) 的 select 对所有输入与旧证书相同，保留 80 位样例的 12/256 种子命中数，沿用 Shift.Answer、Coin.solve 条件接口。失败不能当作无条件合数拒绝。仍缺统一生成和外部解析、真实栈上求幂与迹、分数检查及装轨接续、重试输出和漏筛合数最迟回退。下一步优先把负侧六次分圆检查和正侧两项直接接到窄帧，核算哪一段可与末次回扫共用。

### 云端续算

独立盘 `${WORKDIR}`。已复核第十七轮 strict.sha256 和 Lucas 第十九轮 final.sha256。使用前轮同一 CLI、GOLDBACH_SITE 和 prepare 命令，logs/live 逐字一致。Cases 初次直接展开巨大整数的位长时中止了本轮该单项编译，改用任意 n.size=131072 的定理后重新通过。复跑从本轮目录开始。

~~~sh
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH LEAN_NUM_THREADS=3
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceInlineTrace RaceInlineQuotient RaceInlineDetect RaceInlineDirect RaceInlineFold RaceInlineVerify RaceInlineLayer RaceInlineRelay RaceInlineObserve RaceInlineStage RaceInlineChain RaceInlineFuel RaceInlineLink RaceInlineSix RaceInlineNarrow RaceInlineEnd RaceInlineShortcut RaceInlineCases RaceInlinePrice RaceInlineCoin RaceInlineAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

[Audit](../../research/uniform/lean/RaceInlineAudit.lean) 共 86 项公理检查，只出现 propext、Classical.choice、Quot.sound。Lean 4.36.0 严格编译与内核重放 21 个模块均通过。21 份源码两端 SHA-256 相同，云端 84 项摘要复核通过，checkpoints/strict.sha256 自身摘要为 `原校验值已省略`。

## 2026-12-13 · 第十九轮，两份独立三轨帧逐列接入末乘

任务 `L-prime-certificates-faster-uniform-bit-race`。以本地主仓 R0314 第十八轮为研究基线，沿用 Lucas 第十九轮 R0311 对协作版 R0180 的云端依赖。与本轮提交前共享主仓核对过 LucasMove、LucasSweep、LucasWatch 和 RaceInline 源码。只重编本轮新增的 RaceFeed 模块。以下均从合法内部帧开始，不含外部证书解析和产生这些帧的步骤。

### 合并帧和逐列对齐

[Pass](../../research/uniform/lean/RaceFeedPass.lean) 在 LucasMove 的 Cursor 上实现依赖状态的逐列输出，m 位列换为 w 位列的单向费用为 (m+w+2)N+2。[Return](../../research/uniform/lean/RaceFeedReturn.lean)、[Fuse](../../research/uniform/lean/RaceFeedFuse.lean) 把预处理与首轮蒙哥马利去程合并，借用原四轨回程和后续轮次。四轨输入列表只用于证明。[Carry](../../research/uniform/lean/RaceFeedCarry.lean)、[Packed](../../research/uniform/lean/RaceFeedPacked.lean)、[Loaded](../../research/uniform/lean/RaceFeedLoaded.lean)、[Trace](../../research/uniform/lean/RaceFeedTrace.lean) 给出合并列 (x块,n块,y块,false) 和两种入口。

- 已经减二的普通差值使用 none。普通迹 x,y<n 使用 raw，在第一次读入时同时得到 x+n−2 和 y+n−2。n≥2 时两者都小于 2n，模 n 正确。携带的四个状态对应实际进位 −2 至 1，涵盖低位借位和最高位进位。
- 设 K 为块宽，N 为列数，N>0，奇数 n 满足 4n≤(2^K)^N。M=(16K+8)N²+4N 为原四轨乘法费用。合并帧主段为 M−KN。与单独做两次换帧再调四轨乘法的分项和相比，少 (14K+8)N+4。这个分项和只作价格对照。

[Buffer](../../research/uniform/lean/RaceFeedBuffer.lean)、[Zip](../../research/uniform/lean/RaceFeedZip.lean)、[Align](../../research/uniform/lean/RaceFeedAlign.lean)、[Separate](../../research/uniform/lean/RaceFeedSeparate.lean) 处理 A、B 各一份标准 ready 的情况。先读 B 当前列，暂移已配对的前缀，取 A 当前列，压入合并列，最后把前缀和新列一起送回 A。列数无上限，额外对齐费为 (2N²+3N)(3K+2)+4N+3。此路径已接入同一程序，计时见 [Clock](../../research/uniform/lean/RaceFeedClock.lean)。

### 无需对齐的三轨程序

[Stream](../../research/uniform/lean/RaceFeedStream.lean) 重新证明 LucasSweep 的三轨模拟，允许被乘数与乘数不同。第 i 轮只用乘数的第 i 个块。A 放第一份 ready，B 放第二份 ready。每轮从 B 顶消费一列，再在未读部分之上暂存 A 的去程输出。回程恢复 B 的剩余输入，A 保留被乘数、模数和累积量。其余输入、两栈底均不参与当前算术。四轨编码仅在模拟证明中使用。

[Offset](../../research/uniform/lean/RaceFeedOffset.lean)、[Engine](../../research/uniform/lean/RaceFeedEngine.lean) 在 A 首次去程修正所有普通迹块，在 B 每次读入时修正一个块。末次回扫检查冗余结果是否为 0 或 n。用乘法热点判定最后一轮，另外读取 B 的结束标记。程序的有限控制只依赖 K 和列编码，没有为 N 预留整帧寄存器。有限表尚未物化，也未证明在 Lucas 的特定地址上限内。

[Rounds](../../research/uniform/lean/RaceFeedRounds.lean)、[Live](../../research/uniform/lean/RaceFeedLive.lean) 证明任意燃料下的制证与验证 loop 等式。制证模式保留已有输出，不产生新的证书位。验证模式读证书尾，存在多余位时拒绝。制证模式多一步停机，验证模式共加两步。[Port](../../research/uniform/lean/RaceFeedPort.lean) 的 Stream.onward 可在读完 B 末标记时直接接后继，交付 A 上 ready d N z n，z<2n 且 (2^K)^N z ≡ XY mod n，X、Y 为两路修正后的代表。Stream.route 让后继收到与第十七轮 w.run n 一致的布尔值。改接后继时主段计时截止到后继入口，后继每一步需继续收费。

[Scaled](../../research/uniform/lean/RaceFeedScaled.lean) 允许已减二的两项差值分别带不同的单位倍率，包含两种不同的蒙哥马利缩放。只要各自小于 2n 且与对应差值的比例经过证明，最终积的零性不变。尚未减二的缩放迹需减去同倍率的二，不能直接走 raw。两种证书入口都要先有 readySix，包括布局、计分、六次分圆和顶层等式，以及合法帧与两个已核实迹值之间的对应。

### 精确时钟与边界

[Price](../../research/uniform/lean/RaceFeedPrice.lean) 给出不含后继的主段 T=(12K+8)N²+(3K+6)N+1。与三轨一次平方的价格相比，增加 (3K+2)N+1，即读完 B 的第二份输入。相对合并帧的节省为 4KN(N−1)−2N−1。K≥1 且 N≥2 时严格节省，单列时多 3 步。这一比较以各自的入口已就绪为条件。

| K 与 N | 上轮四轨已装好 | 合并三轨首趟融合 | 独立两帧先对齐 | 独立两帧逐列读 |
|---|---:|---:|---:|---:|
| 32，3 | 4694 | 4598 | 7259 | 3837 |
| 16384，9 | 21234350 | 21086894 | 30377039 | 16368321 |

表中均为验证模式到停机。独立两帧之间的比较有相同入口，九列省 14008718 步。制证模式对应逐列末段为 3836 和 16368320 步。对于任意 K≥16384、b≥8K、N=⌊(b+K+1)/K⌋，Stream.window 证明 512(T+2)≤b²。Stream.charged 进一步把合法缩放输入、费用、足量燃料、少一步为 none 和接受可靠性放在一起。这里不推出完整算法符合 Coin.cap。

[Cases](../../research/uniform/lean/RaceFeedCases.lean) 固定 K=32，使用同一个 raw 入口。80 位素数 604462909855043753607169 的两个普通迹从独立三列帧读入，空证书尾接受，多余位拒绝。合数 14299=79×181 的普通迹为 13511、11405，其差值分别非零而乘积为零，三列同样 3837 步后拒绝。该测试只说明此末段可迟拒，未证明合数能通过 Coin 前筛。模 9 单列输入 0、1 用于测试借位和 497 步时钟，判的是差值积非零，未给出模 9 的素性证书。

尚缺两份迹的真实产生过程、同一后端的外部限长与合法性检查、分数门及失败回退，特别是生成第二份迹时如何保留第一份以及两份的缩放。下一轮优先把共享迹计算树产生的结果接入两栈，核算进入当前程序的实际路径。Lucas 第二十二轮的单份清轨结果不能直接当作两份独立帧。

### 云端续算

云端独立盘 `${WORKDIR}`，复核 race-inline-1213 和 lucas-nineteen-20261213 的既有检查点。logs/live 与上轮逐字相同。最终内核重放分组为 race-feed-1213-0 至 -6，日志为 logs/replay0 至 replay6。增加后继后重新编译和重放了 Rounds 及下游，保留每项 .step 和 .verified。复跑命令如下。

~~~sh
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH LEAN_NUM_THREADS=3
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RaceFeedPass RaceFeedReturn RaceFeedFuse RaceFeedCarry RaceFeedPacked RaceFeedLoaded RaceFeedTrace RaceFeedBuffer RaceFeedZip RaceFeedAlign RaceFeedSeparate RaceFeedClock RaceFeedStream RaceFeedOffset RaceFeedEngine RaceFeedRounds RaceFeedLive RaceFeedPrice RaceFeedCases RaceFeedScaled RaceFeedPort RaceFeedAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

[Audit](../../research/uniform/lean/RaceFeedAudit.lean) 共 78 项公理检查，只出现 propext、Classical.choice、Quot.sound。Lean 4.36.0 严格编译和内核重放 22 个模块全部通过。22 份输入源码两端 SHA-256 相同，云端 88 项校验通过，checkpoints/strict.sha256 自身摘要为 `原校验值已省略`。

## 2026-12-13 · 第二十轮，缩放迹换栈与从地址零开始的一位制证验证

本轮在第十九轮 `R0069` 基础上，使用 Lucas 第二十三轮 `R0070` 的 LucasTrie、LucasReach 和 LucasRoom。新模块在 `BitRace.OrbitEnd.Feed.Port` 及子命名空间 `Entry`。入口为 [Fixed](../../research/uniform/lean/RacePortFixed.lean) 的 `Entry.samePair`。本地提交可用 `git log -1 --diff-filter=A -- lean/RacePortFixed.lean` 定位。

**同一对程序覆盖任意输入和任意证书的停机、少一步无结果、成功制证与验证一致、接受可靠性。素数成功覆盖依旧缺失。** 固定 K、N 和两函数 W、A 后，程序对所有 n 使用同一控制表。W 从模数选取配方，A 从模数和一位选择给出根，根按窗口截取。只有长至 KN 位的前缀可以进入表内算术，任意更长输入在第 KN+1 位转向拒绝。任意配方不能绕过机器内的门和末乘。表按有限状态定义，未物化或枚举，不能把表内算术当成任意宽度的免费运算。特别地，N=12、K=16384 也只能容纳至多 196608 位的输入，且 4n≤R 还需余量。

### 两条内部路径

1. [Shift](../../research/uniform/lean/RacePortShift.lean)、[Move](../../research/uniform/lean/RacePortMove.lean) 与 [Pair](../../research/uniform/lean/RacePortPair.lean) 处理两份缩放迹。记 R=(2^K)^N、W₀=(3K+2)N。对 z≡Rx (mod n)，规范化为 (z+n−(2R mod n)) mod n。结果小于 n，是 x−2 的单位倍代表。A 栈自顶向下为 Y 帧、X 帧和底 a，B 栈为底 b。先将 Y 修正并保序送往 B，再原地修正 X。每次读 W₀ 位、弹结束位、写含结束位的 W₀+1 位，末乘前保留两栈底。两段总计 4(W₀+1) 步。此入口对所给两帧的来源保留同余与范围前提。
2. [Root](../../research/uniform/lean/RacePortRoot.lean) 和 [Branch](../../research/uniform/lean/RacePortBranch.lean) 从普通根 a 和 n 的单帧读取，核对列数、余量、readySix 和共享树的两个降阶输出。由 Tree.start 证明 leaves 与 traces 一致。两输出各自缩放和修正，再将标准帧写到 B、A。内部成帧入口通过时多付 3(W₀+1) 步，未过门读 W₀ 位后拒绝。LucasFeed 保留 A 的原结束位，比本入口少 2 步。本入口有独立的失败出口。
3. [Wire](../../research/uniform/lean/RacePortWire.lean)、[Write](../../research/uniform/lean/RacePortWrite.lean) 的写回只保留种子、目标栈和倒数位置。初始读帧使用 LucasTrie.read。任意栈底得以保留。读写定理的内部输入是正规帧，不能充当对任意外部字串的解码证明。

### 真正的外部入口

[Entry](../../research/uniform/lean/RacePortEntry.lean)、[Read](../../research/uniform/lean/RacePortRead.lean)、[Replay](../../research/uniform/lean/RacePortReplay.lean) 从地址零、n.bits 和空栈执行。先读一位选择，再逐位读取 n。读完时表内已有种子，直接用 direct 写两帧，故不再叠加内部读帧路径。全部外部输入均由程序自己构造正规栈。制证读一位并写一位，验证读一位并在结束前检查空尾，均含停机。令 L=min(n.size,KN)，T=Stream.time K N。

| 路径 | 精确步数 |
|---|---:|
| 空证书验证 | 2 |
| 越界或门拒绝，有首位 | L+4 |
| 通过门后接受、末乘拒绝或长尾拒绝 | L+4+2(W₀+1)+T |
| 已成帧的单根内部入口通过门，含验证尾检 | 3(W₀+1)+T+2 |
| 已成帧的两份缩放迹入口，含验证尾检 | 4(W₀+1)+T+2 |

[Machines](../../research/uniform/lean/RacePortMachines.lean) 将两码装入同一个 BitRace.Machines。只有 [false] 和 [true] 两个随机叶，各重 1/2，前缀无冲突。成功叶回放原位，验证任何多余位都拒绝。表内转移按 seed 和位置指定一个指令，不给访存增加未定义的算术指令。外部入口只在输入结束时查相应结果，不预读 n 或证书尾。

[Cases](../../research/uniform/lean/RacePortCases.lean) 的同一张 K=32、N=3 表在短输入选 late，长输入用 issue blank n 11 5，另一分支根取零。80 位素数 604462909855043753607169 的成功支 4509 步，失败支 84 步，成功率 1/2，按 Machines.G 为 4593 步。路径 [42] 合法，制证与验证基准分别只有 3360 和 3280，故该样例两项均超时。合数 14299=79×181 的两支分别 4443 和 18 步，均拒绝。缩放迹 3915、4035 正确修正为 7663、7783，乘积模 n 为零。直接减二得到 3913、4033，误过非零门。超长输入 2^96 配单比特证书在第 100 步拒绝。

### 有限地址、时限及缺口

[Size](../../research/uniform/lean/RacePortSize.lean)、[Room](../../research/uniform/lean/RacePortRoom.lean) 给出 K≥5、N≤12 时的完整地址比较。带外部入口的一对程序各自，以及两份缩放迹的独立程序，各自的 Replay.Addr 总数都不超过旧三轨扫描程序 Mode × PC Old 的地址数。含全部末乘、前缀、写回和编译器地址。该比较只衡量有限表大小，不代表机器已能在通用硬件上物化。

[Price](../../research/uniform/lean/RacePortPrice.lean)、[Race](../../research/uniform/lean/RacePortRace.lean) 证明固定 K≥16384、N≤12、b≥8K，任意证书 v≤limit，非空成功集时 G≤2·limit，其中 256·limit≤b²。每条合法路径首边给出 b²<2·bill，因此同一对程序满足所有路径的验证时限和有成功叶时的制证时限。K=16384、N=9、b=131072 时，外部通过门的时钟为 17384169 步，单根与双缩放内部入口分别为 17695482 和 18137869 步。这个计时没有给出该位长存在成功叶的证明。

仍缺任意长素数可成功制证、Miller 比较和超窗后继。当前超窗必拒，不能直接接入要求素数全部有成功叶的总程序。下一轮优先研究以固定块宽、多趟扫描处理超过 KN 的输入，将表内 W、A、共享树的算术及失败回退改为有时钟的可组合后继。保留本轮程序作有限窗口对照。

### 云端续算

~~~sh
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH LEAN_NUM_THREADS=3
cd verify
sha256sum -c ../checkpoints/strict.sha256
for m in RacePortShift RacePortWire RacePortWrite RacePortMove RacePortPair RacePortRoot RacePortBranch RacePortEntry RacePortRead RacePortReplay RacePortCases RacePortMachines RacePortSize RacePortRoom RacePortPrice RacePortRace RacePortFixed RacePortAudit
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译和内核重放 18 个模块，18 份输入两端 SHA-256 相同。[Audit](../../research/uniform/lean/RacePortAudit.lean) 的 56 项公理检查只出现 propext、Classical.choice、Quot.sound 或无依赖。72 项云端文件校验通过，checkpoints/strict.sha256 自身摘要为 `原校验值已省略`。

## 2026-12-13 · 第二十一轮，双侧素性判据与证据需求量压缩

完整论证、反例、文献、算术费用与复用条件见[双侧阶、单标量范数与四次约数证书](2026-12-13-bilateral-quartic.md)。本轮用同一素因子上的对齐替换单纯计分。39367 分别以 F=9、H=7 和 F=3、H=7 重证。后一版本只验一个标量的六次同余及五个坐标。1651、13201、97 分别验证首行、严格截断和平凡分解边界。

对 k≥1，Tower.allFactors 从一个范数同余推出每个素因子同时满足模三与模 7^k 限制。Quartic.bands 以 3125 n³Q³<M¹⁰ 保证每个几何区间存在至多四根的非零短多项式。scale 给出 69 段的无界参数定理。Tower.proof 已在 211 位样例上组合验证，M 为 70 位，旧计分 139，n>2M³。格向量及区间核验有额外成本，单标量高阶排程的算术量也超过双标量。未解决所有素数的见证获取、失败回退、统一双栈程序或时间界。

### 云端续算

本地源码可用 `git log -1 --diff-filter=A -- lean/RaceSumScale.lean` 定位，前轮 `R0315`。复核 ${WORKDIR}/checkpoints/strict.sha256。

云端独立盘 `${WORKDIR}`。本地 Lean 与脚本只上传输入，云端 verify/RaceSumSample.lean 由格证书自动生成，不回传。检查点 checkpoints/sample.json 存每段格向量，sample.compact.json 存压缩段。第一个运行的旧端点检查中断后从两段续算，再从十二段续算压缩，见 logs/sample、final 和 compact。内核重放分组为 logs/replay0 至 replay5。重放命令如下。

~~~sh
cd ${WORKDIR}
export TMPDIR=$PWD/tmp TMP=$PWD/tmp TEMP=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state PATH=${WORKDIR}/rootfs/opt/lean/bin:$PATH LEAN_NUM_THREADS=3
cd verify
sha256sum -c ../checkpoints/strict.sha256
python3 -B race_sum_probe.py ../checkpoints/sample.json
for m in RaceSumRecover RaceSumNorm RaceSumExample RaceSumSharp RaceSumQuartic RaceSumBox RaceSumThreshold RaceSumCover RaceSumTower RaceSumDescend RaceSumJoint RaceSumProof RaceSumInterval RaceSumScale RaceSumAudit RaceSumSample
do
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../released/$m.olean $m.lean || exit 1
  leanchecker -v "$m" || exit 1
done
~~~

Lean 4.36.0 严格编译与内核重放通过。15 份本地 Lean 源码和脚本与云端输入 SHA-256 相同。48 项定理审计和自动生成的 Sample.prime 只用标准公理或无依赖。云端 68 项文件核验通过，checkpoints/strict.sha256 自身摘要为 `原校验值已省略`。

## 2026-12-13 · 第二十二轮，扭转迹与稀疏三次进位

详见[单标量证书、进位终检、一般余类及六次捕获](2026-12-13-twisted-trace.md)。从 s=1 直接投影，删除寻找三次根的长幂。211 位实例已用 7²⁴ 与 7²¹ 分别重证，均只需一标量，无格向量。验证分别用 95、83 次基环乘积，投影分别用 282、298 次。新判据保留奇阶全部降阶主理想，支持重素因子。模拟的标量核和制证核仍远超 211 位路径预算，冻结命题未解决。

续算从本节所在 Git 提交和云端 ${WORKDIR}/checkpoints/strict.sha256 开始。下一步优先研究如何把同一输入上的投影和阶检查合并，以及如何把稀疏输入的进位约束扩展至一般输入。仅在组合入口能够廉价得到参数时才考虑提高证明次数。

## 2026-12-13 · 第二十三轮，双 Lucas 投影和有限进位

详见[七倍投影、有限进位与非对称六次捕获](2026-12-13-radix-carry.md)。联合投影按原式用 258 乘，显式线性首尾用 240 乘，逐层下降每次加四乘。211 位实例改用 7²⁰，七张小表覆盖 568 个进位，独立内核重放。更低两级仅纸笔边界和有限筛。高二进赋值分支用非分裂二次群的一个坐标消去单独求根的长幂。E0a 实际阶分块与非对称六次捕获已跨仓联编。物理模拟中二进制并排仍领先七倍图，各版仍大幅超出冻结比较路径。

续算从本节所在 Git 提交及 ${WORKDIR}/checkpoints/strict.sha256 开始。下一步先比较同一窄帧上的投影、筛查、失败和停机总费用，尤其关注高二进赋值分支的求逆和输入覆盖。

## 2026-12-13 · 第二十四轮，联合次数界与装帧取样

详见[联合次数、满阶与首次装帧取样](2026-12-13-coupled-degree.md)。完整二幂与七幂共用一个末端同余。高次分母可复用作共同素因子保护。冻结期望费用迫使廉价成功概率大于 1/U。固定域判零和逐层独占写回模型受联合次数限制。与 E3 第三十轮联编后，首次装帧可按位取样，同一对固定机器的验证最坏时钟和生成平均费用归约已经内核重放。仍缺满足前提的全域素性算术核心。

云端 ${WORKDIR}/checkpoints/strict.sha256 可续算。下一轮优先研究如何在同一有限控制内绕过每层整帧写回，并核算失败、回退和生成端自检的全部费用。

## 第二十五轮，固定 Gauss 起点、双差与共轭秩

详见[固定起点与提升后的判空](2026-12-13-gauss-delta.md)。原三表在目标素数中覆盖 171/196，替换两个小指数方向后为 2325/2401。恶意证书给出六种方向，二类差值步长可达 2L² 和 2AL。27 通过定向固定迹，必须另验因子。原表三个共轭的乘法独立性使同一短标量指数在全部分量命中的路线受到限制。已接 E3 的条件归约，尚缺满足整机时限的全域算术核心。云端 ${WORKDIR}/checkpoints/strict.sha256 可续算。

## 第二十六轮，一字六次代数与短消去格

详见[研究报告](2026-12-13-hex-orbit.md)。单个随机字确定六次代数和两底数。四个分圆方向合并后全部因子至多六类，群环格有 6J 包含式和 6H 短基上界。每个单位三条混合关系可恢复原两条长幂等式。给定已认证的有效模数并完成数学投影，b≥524289 时命中率大于 1/10。次指数光滑部在密度一的素数上不足，廉价大模数和合规双栈排程仍缺。云端 ${WORKDIR}/checkpoints/strict.sha256 可续算。

## 第二十七轮，十三次分圆单位与两次取余

详见[十三次单位根与两个隐藏阶](2026-12-13-thirteen-clasp.md)。六次主式给出同一素因子上的完整二部和三个非平凡隐藏块，三块两层格的 11/64 界有显式有限参数。另取 C=(n−1)/(3P)≡1 mod 2P，在辅助根及降阶条件下，二次环主式配两次取余在 P⁶≥n 时免格，单格充分界可到 2/13。154 位实例做了 5 个窗口。仍缺一般覆盖及合规双栈算术程序。云端 ${WORKDIR}/checkpoints/strict.sha256 可续算。

## 第二十八轮，零成功率下的恢复与标量证书

详见[零成功率下的恢复与标量证书](2026-12-14-ratio-zero.md)。在有界奇数比例下用两种开方和仿射扫描恢复因子，允许任意二进赋值差。独立认证较大奇素因子 q 后，n=1+2pq、1≤p≤q 只验非平凡 q 阶标量。特殊族的 q−1 二部达到 n^(1/8+ε) 即可用辅助单格。已复核 7 个 256 至 1024 位实例。短随机字与群运算限制见第 5、6 节，未解决一般覆盖和冻结双栈时限。云端 ${WORKDIR}/checkpoints/strict.sha256 可续算。

## 第二十九轮，未知联合阶与隐藏商的数位

详见[联合阶与五次幂界](2026-12-14-duo-order.md)。已内核证明重复合数块计分、局部联合阶立方判据、911 实例及压缩证书的首位判素定理。取 M 为 n−1 的完整二部，若 (n+1)/2 有非平凡块 D 且各素因子为 1 mod M，可从 n 做一次幂与 gcd 尝试发现。合格见证下，5n<M⁵ 时用八次消元免去第二条标量链。十例盲验至 1277 位。负三扭转短字有条件族上的无 GRH 保证，全域 8/π² 只在解析输入下保证联合生成。一般块来源和真实整机预算仍缺。云端 ${WORKDIR}/checkpoints/joint.sha256 可续算。

## 第三十轮，隐藏阶与一次开方

详见[一次开方与相邻互素模数](2026-12-14-square-order.md)。任选一侧的单个投影即可在同一真实素因子上给出隐藏阶乘积。系数从高到低精确恢复，只取一次整数平方根和一次 gcd。两块、三块的基数可分别取五次和七次根量级。允许每个因子写成 iM+z、|z|≤i，故可用互素的 M 和 M−1。Lean 已重放局部阶到两块素性、标量与迹入口、907211、卷积递推和自适应查询限制。12 个自动盲验及两例相邻模数均过。仍缺一般块发现和连续全宽运算时限。云端 ${WORKDIR}/checkpoints/strict.sha256。

## 第三十一轮，公开余数与阶商截断

详见[公开余数与局部实际阶](2026-12-14-interval-order.md)。n−1=AC，合数相容的实际阶 E=Af 必有 f≤⌊2(C−R)/(AR)⌋，R 为 C 模 A 的最小正代表。用一次合并降阶排除全段，允许余标签带小素因子，已由标量输入内核证明 66067。另证公开中心的整数窗口、匿名余块和无 I|J 假设的自适应查询键。纸笔证明固定次数整体低系数表示零密度，新窗口允许正比例的素数且顶指数小于平方根，但该选块仍需指数规模搜索。六组盲验含真正降阶，连续样本另列。统一廉价选块和完整双栈时限仍缺。云端 ${WORKDIR}/checkpoints/strict.sha256。
