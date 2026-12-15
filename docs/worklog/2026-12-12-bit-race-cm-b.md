# 逐位双栈素性证书竞速 · B 的 CM 最低成本

2026-12-12 · [母题 L-prime-certificates-faster-uniform-bit-race](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) · [CMPath.lean](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/CMPath.lean)

对每个自然数 $b$，同一条完整路径同时达到生成最低成本 $U(b)$ 和核验最低成本 $V(b)$。因此母题的两组严格比较只需要分别与 $U(b)$、$V(b)$ 比较。这里衡量的是冻结定义中的逐边费用。本文不涉及程序实现、Miller 见证或母题提交。

## 如何接入母题

原始证明提交为 `R0241`。相对 `origin/main` 基线 `R0219`，该提交只增加一个辅助模块。入口保留冻结命题，文件头增加以下一行。

```lean
import Conjectures.PrimeCertificates.FasterUniformBitRace.CMPath
```

在固定位数 $b$ 已处理 Miller 条件后，剩下的目标以 `(∃ xs, path b xs) ∧ ∀ xs, path b xs → ...` 开头。设 `hG` 和 `hv` 分别为下面两条证明。

```lean
-- hG 的类型
∀ p : ℕ, p.Prime → p.size = b → G p < (BitRace.CM.U b : ℚ)
-- hv 的类型
∀ (n : ℕ) (c : List Bool), n.size = b → c.length ≤ budget b → v n c < BitRace.CM.V b
```

可用 `exact (BitRace.CM.cm_iff b G v budget).mpr ⟨hG, hv⟩` 完成整个 CM 目标，反向用 `.mp`。预算函数作为参数传入，无需改动母题中的局部定义。若在外层合取尚未拆开时使用，先把路径部分从 Miller 命题中分离。单独比较可用 `(BitRace.CM.gen_iff b G₀).mpr h` 和 `(BitRace.CM.ver_iff b v₀).mpr h`，这里 $G₀$ 是单个有理数，$v₀$ 是单个自然数。等于门槛也不满足条件。

| 子任务 | `BitRace.CM` 中的接口 | 结论或用途 |
|---|---|---|
| B1 | `q_lt`, `path_nil`, `path_cons`, `path_canonical`, `exists_path` | 合法路径分解、递归下降、全域存在 |
| B2 | `U_small`, `V_small`, `U_step`, `V_step`, `bill_canonical`, `bill_U`, `bill_V` | 截止、递推和实际账单 |
| B3 | `q_mono`, `minCost_mono`, `U_mono`, `V_mono` | 单调不减 |
| B4 | `minCost_le_bill`, `U_le_bill`, `V_le_bill` | 每条合法路径都不低于递推值 |
| B5 | `edge_lower`, `square_le_bill`, `bill_lower`, `V_lower` | 单边、后缀、完整路径和最小值下界 |
| B6 | `U_upper` | 全域二次上界 |
| B7 | `V_le_U`, `V_lt_U`, `U_lt_mul_pred`, `U_le_square`, `two_sq_lt_three_V`, `two_sq_lt_three_U` | 费用比较及 65、2048 两个阈值 |
| B7 渐近 | `cost_error_isBigO`, `U_error_isBigO`, `V_error_isBigO` | 自然数趋向无穷、误差取实数值 |
| B8 | `gen_iff`, `ver_iff`, `cm_iff` | 单项和整段量词消去 |

## 数学证明

### 路径与计费

冻结的 `edges` 取 `(b::xs).zip xs`。空表表示停在 $b$，此时合法当且仅当 $b≤64$。对非空表 $j::xs$，去掉首边后末节点不变。尽管 `getD` 的默认值从 $b$ 变成 $j$，两次取末项的列表都非空，默认值均不会用到。故合法性恰好分成 $64<b$、$q(b)≤j<b$ 和后缀合法三项，其中 $q(b)=⌊b/2⌋+2$。

在 $64<b$ 时有 $q(b)<b$。路径和成本都以 $b$ 为递减度量，分别返回 $q(b)$ 接续的表和

$$
C_k(b)=b(q(b)-1+k)+C_k(q(b)).
$$

当 $b≤64$ 时分别返回空表和零。冻结费用先做自然数减法再加 $k$。因 $q(b)≥2$，取 $k=1$ 才可把首费化为 $bq(b)$。取 $k=0$ 得 $b(q(b)-1)$。分别记 $U=C_1,V=C_0$。按 $b$ 强归纳，由表首分解知路径合法且实际账单等于 $C_k(b)$。

对任意 $a≤b$，按 $b$ 强归纳。若 $a≤64$，左边为零，已覆盖 $64$ 跨到 $65$ 的情形。否则两项都递推，$q(a)≤q(b)<b$，首费按两因子单调，后缀按归纳假设单调。因此每个 $C_k$ 都单调。最后按任意合法列表归纳。首步 $j≥q(b)$，首费不小于标准首费，且 $C_k(q(b))≤C_k(j)≤\mathrm{bill}(j,xs,k)$。两项相加即得全局最优性。

### 显式界和比较

任意边 $b→j$ 满足 $2j≥b+3$ 和 $2(j-1)≥b+1$。后式乘 $3b$，前式平方，得到

$$
6b(j-1)+4j^2 ≥ 3b(b+1)+(b+3)^2 = 4b^2+9(b+1).
$$

先对路径归纳证明 $4b^2≤6\,\mathrm{bill}(b,xs,0)+16384$。空路径使用 $4·64^2=16384$，非空路径用后缀界消去 $4j^2$。若 $b≥65$，路径必有首边，保留首边多出的 $9(b+1)$ 后再代入标准路径，得到 $4b^2+9(b+1)≤6V(b)+16384$。

生成费用用强归纳，$b≤64$ 时显然。否则写 $q=q(b)$，用 $2q≤b+4$ 及其乘 $b$、平方所得的两个界，得到

$$
3U(b)≤3bq+2q^2+24q≤2b^2+22b+56≤2b^2+24b.
$$

标准路径首费相差 $b$，后缀有 $V≤U$。结合 $27b<b^2$ 得到 $b≥65$ 时 $V(b)<U(b)<b(b-1)≤b^2$。当 $b≥2048$ 时，$9(b+1)>16384$，故 $2b^2<3V(b)≤3U(b)$。于是对任意夹在 $V$ 与 $U$ 之间的函数 $f$，转为实数有 $0<f(b)-\tfrac23b^2≤8b$。这给出两条 Mathlib 的大 O 结论。

对于任意路径上的严格比较，正向代入标准路径，反向用最优性和严格不等式传递。生成一侧先把自然数的不等式转为有理数。两个方向都保留原有的素数、输入和证书量词。

## 核对记录

原始版本经过严格编译和内核重放，核对了 8 个定义和 39 条定理。64、65、128 位的边界样例均通过。128 位的标准后续节点为 `[66, 35]`，最低生成与核验费用为 10758 与 10564。协作接口 `BitRace.Integration.affordablePath` 已把标准路径和平方界组合为 `AffordablePath b`。

[协作仓库的构建和复验步骤](../../README.md#构建和复验)
