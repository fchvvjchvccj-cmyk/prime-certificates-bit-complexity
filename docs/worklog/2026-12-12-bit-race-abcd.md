# ABCD 总装与版本记录

[官方题面](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) · [总装入口](../../BitRace/ABCD.lean) · [冻结原文](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace.lean)

本轮完成 A、B、C、D 的合并。E 和 F 仍需给出严格时间界。早期工作日志中的待办项按各自提交时的状态保留。

## 已证明的接口

全部入口位于 `BitRace.Integration`。导入 `BitRace.ABCD` 后可直接使用。

| 入口 | 假设与结论 |
| --- | --- |
| `first_times` | 给定 D 的两项正确性，制证机在每个随机叶上的计时和核验机对任意串的计时都等于 A 的首次停机时间。 |
| `millerWitnessD3` | C 在所有 $b\ge65$ 上无条件成立。与 D3 的 Miller 函数按定义相等。 |
| `miller_of_generator` | 给定 $b\ge65$ 和 F，使用 B 的最低成本路径及 C 的见证得到同位数 Miller 比较。 |
| `target_iff_speed` | 固定正确机器对 $M$ 和 $b_0\ge65$ 后，目标等价于从该起点起同时满足 E、F。 |
| `frozen_iff_minima` | 对原题双向归约。保留外层存在量词、正确性和同一组计时，把所有路径的比较化为两个最小费用比较。 |
| `fixedPairABCD` | 无条件给出一对正确的固定机器、首次计时和素数期望成本。该构造达到目标当且仅当其判定时间满足下文的不等式。 |
| `frozen_of_winner`、`frozen_of_fastDecider` | D3 的一位证书方案已有 C 的证明，分别只需要 `D3.HasWinner` 或 `D3.FastDecider`。 |

## C 怎样接入 B 和 F

令 $k=b-1\ge4$。在 $2^k$ 和 $2^k+1$ 两个起点中，按模 3 的余数选择一个应用 Bertrand 定理，得到 $2^k+1<p<2^{k+1}$。因此 $p-1$ 不是二的幂，去除所有 2 因子后的商至少为 2。又有 $\log p\ge k/2$ 和 $k^2/2\ge k+3$，同时 $p-2\ge k+3$。取最小值和下整后的上限至少为 $k+3$。由此

$$
\operatorname{miller}(p)\ge(k+2)(k+1)>b^2.
$$

从 $b\ge65$ 起，B 给出 $U(b)\le b^2$。对每个同位素数 $r$，F 只要证明 $G(r)<U(b)$ 即可。同一个 $p$ 对所有 $r$ 都有效。详见 [MillerLower](../../BitRace/MillerLower.lean) 和 [CMPath](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/CMPath.lean)。

## 两条速度路线

**一般证书方案**要求同一对固定机器满足以下两条严格界，起点可取两个阈值和 65 的最大值。

- E 对所有 $b$ 位自然数 $n$ 和长度不超过预算的每个串 $c$，证明 $v(n,c)<V(b)$。核验正确性和停机仍须覆盖超长串。
- F 对所有 $b$ 位素数 $p$，证明 $G(p)<U(b)$。分子计入所有随机叶的步数，分母只计成功概率。

**一位证书方案**中，合法格式为 `[false]`。记消除空跳转后的判定时间为 $u(n)$，则合法格式核验用 $u(n)+2$ 步，生成用 $u(n)+1$ 步。因 $V(b)<U(b)$，对这对机器只剩

$$
\forall b\ge b_0,\quad\forall n\text{ with }n.\mathrm{size}=b,\quad u(n)+2<V(b).
$$

这条不等式覆盖合数。已有的多项式上界没有给出所需的常数和次数。替换程序时必须同步更新正确性和时间证明。快速判定机是充分条件，原题仍允许其他证书和随机方案。

## 可追溯的版本

| 提交 | 内容 |
| --- | --- |
| R0234 | 共同基线、机器模型和条件组合定理 |
| R0235 | A、B、D1–D3 及统一判定机原始证明 |
| R0236 | A、B、D 接入共享定义，附研究笔记和审计工具 |
| R0237 | C 的严格下界和仓库见证 |
| R0238 | 合并双方历史，后续提交提供总装和扩展审计 |
| R0239 | ABCD 证明入口和六项独立核对 |
| R0240 | 上游增加的 Lucas 共享幂证明与测试，独立于原题 |

## 复验范围

固定 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。题面 API 的 `statement` 与 `D3.Frozen` 右侧按 UTF-8 逐字核对，SHA-256 为 `01f9a26256f47eaf7baeaef7304c4e01922138144592c61bee430e7f4802fc37`。

```sh
lake build
bash tools/bit-race-d3/check.sh --replay
```

审计会在独立模块中核对局部定义、解释器、非竞速条件、C 的严格见证、单前提判定机归约和原题的双向等价，并清点所有项目模块的公理依赖。

## 本轮结果

合并 Lucas 后，默认构建覆盖 40 个 Lean 模块。旧版导入 Mathlib 的模块有模块格式建议，编译成功。独立核对以警告为错误，ABCD 入口共导入 39 个项目模块。审计覆盖其中 1,506 个声明和 6 条核对定理，依赖仅含 `propext`、`Classical.choice` 和 `Quot.sound`。Lucas 的 3 组 Python 测试通过。Lucas 的加法链长度衡量模乘次数，尚未换算成逐位机器的总执行时间。
