# 双栈机首次停机与批量提取

2026-12-12 · [母题 L-prime-certificates-faster-uniform-bit-race](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) · 子任务 A

[FirstHalt.lean](../../lean/Conjectures/PrimeCertificates/FasterUniformBitRace/FirstHalt.lean) 原版只导入 Mathlib，协作版同时导入 `BitRace.Model`。基线为 `R0219`，证明提交为 `R0243`。

## 与冻结机器逐项核对

沿用 `R0247` 的 `UpperUniformPolynomialPair/Machine.lean` 中的定义和单步展开式。旧题 `Pair.lean` 中的 `UniformPair.generate` 和 `UniformPair.verify`给出了上界处的运行等式，`Simulation.lean` 中的模拟允许多给步数。本模块直接处理实际机器的运行等式，不依赖旧题模块，也不假设程序采用旧题的一位证书。

- `Bits = List Bool`，`Code k` 有 `k+1` 个地址。每个地址给出 `Fin 8` 操作码、布尔位和接受 `Option Bool` 的跳转函数。
- `run` 从地址 0、低位在前的 `n.bits`、原串 `w` 和三个空栈开始。每一层 `Nat.rec` 只执行一条指令，停机也用一步。
- 下表中 `x` 是整数输入，`y` 是随机带或证书，`a,b` 是两个工作栈，`o` 是逆序输出栈。读空串的 `head?` 为 `none`，`tail` 仍为空串。

| 码 | 冻结行为 |
| --- | --- |
| 0 | 若 `coins` 为真且 `y` 非空，返回 `none`。其余情形返回 `some (bit,o.reverse)` |
| 1 | 按 `x.head?` 跳转，保留 `x.tail` |
| 2 | 若 `coins` 为真且 `y` 为空，返回 `none`。其余情形按 `y.head?` 跳转，保留 `y.tail` |
| 3、5 | 分别压入 `a`、`b`，跳至 `jump none` |
| 4、6 | 分别按 `a.head?`、`b.head?` 跳转，对应栈取尾 |
| 7 | 压入 `o`，跳至 `jump none` |

## 证明与接口

以下声明均在 `BitRace` 中。

1. **A1**　`loop_zero` 和 `run_zero` 由递归基定义化简。零步即使位于停机指令也返回 `none`。
2. **A2**　`loop_mono` 对较小步数归纳，同时推广较大步数、控制地址和五个串。用 `loop_step` 展开两边，枚举八种指令。停机分支与剩余步数无关，随机带耗尽导致的读取失败与已返回结果矛盾，所有递归分支进入相同后继状态。`run_mono` 代入初态。
3. **A3**　`run_unique` 把两个结果延续到 `max t₁ t₂`，由 `some` 的单射性得出整个输出对相等。
4. **A4**　`firstTime` 用 `Nat.find` 最小化“存在一个返回值”，不预先指定成功标志。失败叶返回的 `some (false, ...)` 同样计时。`firstTime_spec` 用最小性排除所有更早结果，由 A1 证明时间为正，由 A3 保持上界处的输出。`exists_first_halt` 给出题设的五项合取。该函数是非可计算的数学见证，对从不停机的输入约定取零。
5. **A5**　`run_none_before` 从前一步为 `none` 推出更早也都为 `none`。`first_halt_unique h₁ p₁ h₂ p₂` 只要求两组当前步返回结果、前一步为空的等式，即得 `t₁ = t₂ ∧ r₁ = r₂`。
6. **A6**　`extract_first_times` 接受任意指标、有效域谓词及随指标变化的程序、模式、输入、上界、带和输出，逐点保留 A4 的五项结论。以下两个专用接口把时间函数写成母题所需的 `ℕ → Bits → ℕ`。

在入口导入 `Conjectures.PrimeCertificates.FasterUniformBitRace.FirstHalt`。设 `hg` 给出每个 `z ∈ Z n` 在 `bg n z` 步的输出等式，`hv` 给出每个 `n,c` 在 `bv n c` 步的输出等式。可直接写

```lean
obtain ⟨g, gr, gb⟩ := BitRace.exists_generator_times gen Z out bg hg
obtain ⟨v, vr, vb⟩ := BitRace.exists_verifier_times ver ans bv hv
```

`gr n z hz` 是母题的生成器停机条件，`gb n z hz` 证明 `g n z ≤ bg n z`，域外没有停机或上界承诺。`vr n c` 的两个分量给出核验器的两条运行等式，`vb n c` 证明 `v n c ≤ bv n c`，包括超长证书。若另有核验正确性 `sound n c`，可用 `⟨(vr n c).1, (vr n c).2, sound n c⟩` 填入对应合取。

## 核对记录

原始版本独立核对了类型、循环和运行结果。18 项模块声明和 4 条核对定理的公理依赖仅涉及 `propext`、`Classical.choice`、`Quot.sound`。协作版沿用 [Model.lean](../../BitRace/Model.lean) 的 `Bits`、`Code` 和 `run`，以 `run_eq_loop` 证明与原解释器定义相等。

[协作仓库的构建和复验步骤](../../README.md#构建和复验)
