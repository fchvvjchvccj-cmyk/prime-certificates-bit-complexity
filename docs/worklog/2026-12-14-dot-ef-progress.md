# 2026-12-14 Dot EF integration

- All 43 conflicting paths resolved to canonical upstream blobs; no upstream-changed path differs in the integrated tree. Existing byte-identical files remain at their original paths.
- Preserve the seven previously audited EF RootWidth theorems and supporting definitions at BitRace/EF/RootWidth.lean (unchanged source blob R0392). The EF-only RootDriver now imports that module; the upstream RootWidth stays unchanged.
- Static check resolved all 504 reachable project import paths from the preserved module and its driver. The archived strict Lean 4.36.0 and axiom receipts apply to the pre-merge snapshot, not the integrated dependency graph. This maintenance merge was not rebuilt or replayed on 研究环境.
- Research still open: E0a's uniform fast empty-interval decision and frozen two-stack worst-case accounting. No claim of a completed prime certificate.

## P2 checkpoint · 2026-12-14 13:42 UTC+08

**Scope.** This is a research checkpoint, not a verification submission or a proof of the frozen E/F conjecture. Aligned to `origin/main` at `R0393`. All 42 pre-existing project source blobs in the combined active-module closure were matched exactly against the current Dot branch. Only the four new Lean sources below and this worklog change; official declarations and upstream branches are untouched. Vault / 研究环境 full-project replay has not been run.

### Already checked

Each source below compiled in Lean 4.36.0 with auto-implicit and relaxed auto-implicit disabled and warnings treated as errors. The independent named-declaration axiom checks found only subsets of `propext`, `Classical.choice`, `Quot.sound`. The original source/receipt pair is retained in the private recovery snapshot (archive SHA-256 `原校验值已省略`).

| Module under BitRace/Replay | Named audit | Scope |
| --- | ---: | --- |
| StretchPairedRootIsolation | 49 | Arithmetic isolation and exact local terminal check for the convergent; preserves the original root/integral checks. No cold loader or general prime witness. |
| StretchPairedBatchedConvergent | 95 | Bounded high-head Euclidean batching; same result as the original chooser and explicit batch/quotient-digit accounting. Not yet a machine run on its own. |
| StretchPairedBatchedStack | 210 | 189 new declarations and 21 verbatim-mapped EF09 declarations. Real finite Cmd and tail-composable Runs, with exact clock; active stages were conditional on the per-step readback checks. The no-active hot-frame path does not need those checks. |
| StretchPairedBatchedActive | 95 | Unconditional live observation/matrix double sweep under the admissible hot-frame invariant, including arbitrary two stack suffixes and scratch bank within the stated invariant. The whole hot path still requires the local SingleDigit division contract. |

**Exact accounting.** Let `B = ((32w+2)L)+1` be the span for digit width w and L columns. A round-trip sweep uses `4B` real commands; `jump_run` uses exactly `8B`, and `no_active_run` uses `8B` for init and emit. In `clock_exact`, for d≥2, w>0 and R≤A, 2≤D≤A, the selected script satisfies
`ticks + 4B*misses = 4B*(2 + 2K + 6*tries + 5*debt) + 2*tries + 2*debt*(w+1)`,
where K counts active batches and misses≤1 accounts for the last rejected over-bound commit. The proven hot allowance is `4B*(2+20G+5S)+6G+2S*(w+1)` with `G=gas d D` and `S=(A.size-1)/w` (natural division). This is the exact abstract script clock attached to real Runs only where that path's preconditions are met. It excludes input shape, cold load, witness availability, and E/F retry/first-halt accounting. The SingleDigit bit-for-bit simulator passed 3,544 hot frames (no Lean claim).

### Interfaces with collaborators

- [RESEARCH-PRIME-BRIDGES](../RESEARCH-PRIME-BRIDGES.md), §§4–5: reuse a common **actual** prime factor and its single Frobenius direction, verified exponent identities and local nonzero/order witnesses; a nonzero coordinate product is sufficient only with the invertible-order/idempotence hypotheses. For disjoint certified hidden blocks use the product only after coprimeness (otherwise use the proved lcm). The grid requires explicit block containers, lower bounds, same-factor shifted divisibility and margin; do not reduce the offset modulo the known block alone.
- [E0a-star](../E0a-star.md), §§1, 6: the checked single-direction implication is family-specific (odd prime H ≡3 mod 5, N=H⁴+H²−1, and an actual prime factor q≡±1 mod H). Partial certification of large pᵢ requires Hᵢ=uᵢpᵢ and the stated unit-protection and size conditions. No implication follows merely from a large prime outside the table.
- [E3-apex](../E3-apex.md), §7: if the composite-side deterministic certificate proves I∣J for actual joint order M/I, then M/gcd(M,J) divides that order. Reuse the terminal grid only with the same true factor and a certified included Pe where e>1, e≡1 mod P, e∣C, plus the required upstream composite shape and size window. Prime-side success probability does not certify I∣J. Missing port: a typed, same-factor order/orbit witness and compatible block data carrying through the suffix, with a verified cost for generating and checking it. P0/P1 own producing that witness; P2 will consume it, not assume its existence, treat failed input as prime, or multiply unrelated factors.

### P2 assembly and P0 feedback

Build a finite `Replay.Cmd` outer skeleton, compiled to the frozen `BitRace.Code`, with explicit resume PCs, unsigned/canonical layout contracts, and exactly charged physical operations. Stages: input shape/EOF; load and transpose (target linear for the chosen stream layout, not granted to arbitrary distant-field zips); optional stream fusion; kernel call; certificate normalization, bounded read and strict final EOF; ABCD / FirstHalt and whole-program correctness. Each boundary should say which tape suffixes are untouched, which output order is promised, which coins are consumed, and which exact branch-specific tick sum is passed to `Replay.Pair` and the FirstHalt/fuel corollaries. Keep input/proof quantification and refusal branches in the ABCD adapter.

[Lucas quart §§4, 6](2026-12-14-lucas-quart.md) gives cubic cost for repeated quadratic fixed-width sweeps and, under the stated model hypotheses, `Ω(b³/(f+1))` for locally readable deliveries separated by at most f multiplicative-height doublings. It does **not** give a lower bound for every legal two-stack program. Machine-side options:
1. Fuse a fixed number of finite row transducers when order agrees, using finite product control and a bounded delayed row. This is legal and avoids materialization; it only saves constants if the number of intervening levels remains bounded. A variable-depth fusion would need explicitly stack-encoded continuations, no assumption of free access to buried fields, and a count of the extra reads and rewrites.
2. Self-delimited non-fixed frame lengths are legal: an input-dependent length/phase counter belongs on the stacks (not the finite PC); use explicit delimiter/prefix invariants and charge allocating, shifting and retiring each segment. This escapes the **fixed-width premise** only if charged traffic genuinely avoids crossing the full-width cut enough times; changing markers alone does not help.
3. Bit-based/non-algebraic routing is legal using finite Bool cases and charged pops/reads. If it changes the arithmetic tree it falls outside the quartic algebraic-branch argument, but it offers no free random access, oracle or relaxation of the verifier's accepted set. Rejection and valid alternate certificates must still be checked against the same contract.

Next real deliverable: finite shared prefix/transpose and suffix normalizer with branch-local step counts; then an ABCD glue layer parametrized by actual generator/verifier kernel evidence (including exact first halt). Do not extend fixed-width modular constants in lieu of this interface.
\n

## 4. P2 冷启动、制证与有限分域接线（12 月 14 日增补）

基线仍为 `7262456`。下列入口均在 `BitRace/Replay/`，同版本 Lean 4.36.0、同严格开关，逐件编译及 `#print axioms` 审计各退出 0；326 个被审计名含定义和结构，187 条以 theorem 声明，公理并集只含 propext、Classical.choice、Quot.sound。这里的“完成”仅指给定算术核后的参数化外框。

|模块|审计名|源码 SHA-256|
|---|---:|---|
|ColdPair|114|7562a1c6b7950759bb504e0c3e0bd4c2675dd922d27e5b14783ad0f2098495ef|
|ColdPairFuel|30|72e0c79105f3e18f5b16e92913ec1815e53fed19830f1762021b2580b8551d2f|
|ColdPairDirect|55|fbefa1a7ee07aca2e2f33619873d1e8480299cdff488924434e1409d7774cf62|
|ColdPairSeeded|59|3458432fd64eb2ab10161ebc785d82505f1880d5b144b7da52f5add4799c8be4|
|ColdPairDomains|68|beb5c66d10adb0d518509b8a42602b61233b57ac257031f712b2d9a593e21484|

**实际时钟。** 令 b=n.size，m 为冷扫后待清空的低位标记数，0≤m≤b。以 n.bits、空双栈出发，冷入口 F=5b+3+m，交付输入已读尽、A=n.bits、B 空。验证器按小端依次收 y、z 各 b 位，各自低位在前；同时比较两字段严格 < n 并在末次转置融合有界因果列变换。定长字段对的验证总价为 19b+6+m+K+1，其中字段均合法时 K 为内核额外步数加 1，越界时 K 为 1，最后一项为 EOF。任意长度串有真实首停，截短或多余位一律拒绝，E 不得只测正例。

**生成器分清三条路。** 原式回显 G 的双字段选择空间有 4^b 叶，非空不等于足够稠密。Direct 的实际程序不含 opcode 2，生成前缀 P 必须把 y++z 原序交在 A，每次 op4 弹位后 op7 写出；若填满两字段则 G=9b+m+P+5。Seeded 的 fork 只执行 op2 读种子，绝不回显，允许种子长度不同；失败直接 op0，不清栈也不输出。每叶实付 F+T(r)，T 含生产器的一次末端决定；成功加 4b+1（改用末次 op4 判空和 op0 停机）。记 q=成功叶质量，`P̄=Σ 全叶 2^(-|r|)T(r)`，则素数上 q>0 且 `G<U` **等价于** `F+P̄<(U−4b−1)q`。不能把短失败叶的费用丢掉。

**P0/P1 交付面。** 裸数学条件不能替代实际 Runs。每个标签 i 的 `Producers.runs` 只在命中该域时给全种子真实展开；`Verifiers.runs` 在命中且字段合法时，从本域列滤器实际生成的 A 空、B=打包列串起跑。每域 `Delivery` 给三项：每个素数有接受种子、每个接受叶实际栈交出合法且同核能验的证书、所有通过的字段都推出素性。与本对机器的原生 D 双向等价；E、F 也分别等价于所有命中域的 `Verify`、`Generate`。有限个域可各有门槛，统一取与 65 的最大值。冷扫时一次更新有限积状态，末次空读直接跳到选中标签；有限控制表可以变大，逐叶及逐证书增加 **0 步**。quart 识别 M=1、r≥2 及 M=3、r≥4 的 n+1=(M·2^r)^4+(M·2^r)^2，二者由模 3 严格分离。一般域必须交实核，不能默认拒绝。此处可用的只是有限索引积、有限层流变换和真实位分支，并未由此消去 §6 的算术瓶颈。

**边界。** 实测原生 Model、Correctness、Miller、BitRace 和 Replay 的 Tree、Core。首停针对 `BitRace.run` 逐燃料证明，包含前一步与所有更早时刻；`Integration.first_times` 可由原生 D 接入。完整 `FirstHalt` 的 Mathlib 导入曾越过 5 GiB 资源线而停止，故未宣称 `ABCD` 整库、研究环境 或私仓 CI 实跑。原生 `BitRace.assemble` 是条件结论；尚需各域实机算术生产/验核、覆盖与健全性、E/F 的严格速度证据和 B/C 见证，不是全域已胜出。

### P2 · 可变长栈块、提前交接与按序流水融合

BitRace/Replay/ColdPairBlock.lean（SHA-256 d1746ab70621c2ff41692f3c8d4d983d6f0a7ec4a14f0a13b7a97905fb3b3649），直接导入 ColdPairSeeded，不改既有 Domains 接口。这里只解决有编码不变量的栈内子程序，不把准备该入口计为零步。

- 栈顶在左，pack(x) 为每位 d 编成 1,d，末尾单独 0。两后缀 a,b 任意。F 是有限态控制器，每位可保留或删去、改写，以及在这位后交接；G 是按原顺序运行的非中断有限态改写器，每位至多输出一位。G 的额外中断不在接口中；如由接收器状态决定中断，需把其可计算影子并入 F，另证等价。
- 从 A=pack(xs)++a、B=b 和同一外部输入出发，F 消耗 r 位、产生正序 y（长 m），G 输出正序 z（长 p）。结束时 A 为 a；若因 F 提前交接则 A=pack(xs 剩余部分)++a，即使在最后一位命中也保留未弹的 0。B=pack(reverse z)++b。两机以相同末态和中断标志进入同一后续 K。原始 Runs 树和 Seeded.harvest 输出对任意后续 K 的每条随机路径保留，算术核只以真实续体给出。
- 融合版实付 1+2r+2p+[自然结束]。物化基线第一段 A→B 用 1+2r+2m+[自然结束]；第二段 B→A 用 2+4m 还原顺序；第三段 A→B 用 2+2m+2p。两机差 4+8m，仅是这两个具体实现的比较，不是所有实现的下界。不能略去中间转置，反控中 y=(1,0) 时顺序 G 得 (0)，逆序 G 得 (1,0)。
- 子程序后树 t，前缀成本 c。生成器在有效叶 z 的停机时刻为 c+t.time(z)+[接受]·(2|W(z)|+1)，失败叶也必须计 c+t.time(z)；验证器完整时刻为 c+t.time(z)+1。任意燃料、恰好与早一步的值分别由 clocks、seeded_deadline、verifier_deadline 给出。额外的外部入口、预编码和调用者自己承担的时间不在 c 内。
- 非中断遍历的真实物理断帧（没有任何可冒充数据的后缀）拒绝树用 2r+2m+3+[末尾悬空 1]，含最终拒绝。不能将其扩成对任意未保护尾栈的认证：缺 0 时若尾栈恰以 0 起头，整个输入与合法帧逐字相同。提前交接也不保证已检查未读后缀。
- 固定控制状态容纳的是任意输入长度的帧边界以及逐位分支，绝非任意长度输入整体塞入有限控制。此层不推出模平方复杂度下降、P0 通用算术供应、全域判素或首停整机验收。

### P2 · 从空栈直接布好三种入口

BitRace/Replay/ColdPairPorts.lean（SHA-256 039838ee26ad736c7366ab46c39ee1da86b47ae888ca339359f8021983165378），单薄层导入 ColdPairBlock，复用既有 Loader，无改动其上游。设 x 是原外部输入，b=|x|，u 为从栈次序首位开始的连续 1 个数，ℓ=max(0,2u−b)。这一交接在同一张有限 Cmd 表内由已扫描的终观察态决定，不是根据 x 或其长度另造一张表。

- 逐位执行 read、A 的一次压或弹以及 B 的一次压，末次 read 读到 EOF 时 B=x.reverse，A 还留 ℓ 位。再清 ℓ 位并实付一次 A 空弹，它直接转至选中布局。A 为空、B=x.reverse 的逆序入口因此恰花 3b+2+ℓ。
- 普通入口再实付 b 次 B 弹和 A 压，外加一次 B 空弹，以 A=x，B=[] 进入核，合计 5b+3+ℓ，和既有前端账严格相等。
- 帧式入口先付一次 A 压 0，B 每弹一位 d 就在 A 压 d 和 1，最终另付一次 B 空弹；结果 A=pack(x)，B=[]，合计 6b+4+ℓ≤7b+4。不是假设上层事先交付可信帧。空输入也要 4 步，全 1 时不能忽略清理。
- framed_block 从两张空栈及实际 x 出发，外部输入用尽后把上式与已核 Block.debit 相加，进入同一实际续体。actual 把任意前缀账映射回原生 BitRace.run 的任意燃料值。生成器仍需用接受叶真实 A 栈输出证书，验证器仍需独立支付证书 EOF。内部帧的物理终止符和外部证书尾检不是同一件事；无保护后缀不能替代合法编码。
- 已解决的是冷热接线和布局计费。热核所需方向、形状供应及其算术成本须由具体实现另证；不由本模块推出速度、通用判素或整机验收。

### P2 · 两字段输出归一与诚实反控

BitRace/Replay/ColdPairSeal.lean（SHA-256 da0e6638a270256a47ea328d4ff75ef5d26fc837db0c1a3dcde333ba0bc11741）。单模块导入 ColdPairPorts，实际指令仍为 A/B 两栈的逐位压弹和 Seeded.program 终端读出，不把随机输入当作已生成的证书。Costed 对任意余种子、任意燃料给等式，含 T−1、T 与全部更早时刻。若余种子不空，原生生成器停止时返回 none，不能把这当作计费失败叶。

- 双字段口仅反映一种已给定的真实布局：A=z 且无任何其他位，B=pack(reverse y)++b 并有合法 guard。两弹一压共 3|y| 再弹实际终止符 0，恢复为 A=y++z，B=b 完全不读；Seeded 终端在 A 上逐位 op4、op7，最后空弹和停止，共 2(|y|+|z|)+2。合计 5|y|+2|z|+3，两字段各长 n.size 时为 7·n.size+3。不含产生字段或建立帧的成本，亦不证明字段在界内或能通过算术核。
- 若 A 为 D 位废料、B 已有完整 pack(reverse w)++b，必须先清 A，含一次真实空弹；恢复与写出总 D+5|w|+4。缺物理终止或仅余一个悬空 1 且后面确无任何后缀的拒绝账为 D+3|ys|+3+[悬空]，没有 op7 也不会泄漏部分词。入口直接选择失败则 1 步。若后缀能冒充缺失的 0，任何观察者都无法区分，故任意 b 只在实际终止符 0 已有的分支成立。
- 从原外部字 xs 运行 Ports.framed → Block.chain → 一律清 A 并写出结果，设 b=长度、ℓ=max(0,2×首段 1 个数−b)、p=输出长度。原生运行精确总账为 8b+10+ℓ+7p。若提前交接，未消费帧长 D=2(b−r)+1，清理它恰抵掉节省的原位读取；固定 p 时提早交接本身没有加速。
- 反控不是试样推断：单次非扩张融合只能得到 p≤r≤b。在 n.size>0 上这个示例的真实生成机可按时返回 (true,w)，但既有验证器的判定树对 w 一律拒绝，因为所需长度为 2b。因此不能将此示例当作 D。一般域仍需每个素数有至少一条成功叶、所有成功叶实际产出合法字段、每个通过的证书蕴含素数。确定性单叶分支需独立真实供应，不能从随机成功率推得；E 仍管所有验证输入，F 按全部试验实际花费除以成功质量。

## P2：有限算术核的成功地址原位链接（ColdPairLink）

- 文件：`BitRace/Replay/ColdPairLink.lean`，SHA-256 `e7e1dd583b43c4cea209e3a7fbd56a61a5ec5457e6f076b47cfba879a2bca998`；仅导入 `ColdPairSeal`，未改上游。
- `mirror/swapped` 对原始有限核 K 交换两条真实位栈，证明同一运行树在镜像核中仍逐指令成立。因此 `Ready` 用同一随机字两次观察原始执行的 A/B，而不是向机器输入由证明任意指定的见证。只有成功叶必须满足 A=z，B=pack(reverse y) ++ tail，|y|=|z|=b 且满足委托算术谓词；尾栈须在真实终止标志之后。失败无需布局。
- `socket/first_op/replaced/translated` 复用原成功 halt 地址，首条命令就是 op6；不插入额外的跳转或未付费分派。普通指令、分叉和失败 halt 逐个保留。成功叶在抽象树加 3b+1 步，非回显后端另收 4b+1，**相对本来已含最终 halt 的原核**净加 7b+2；这和独立输出从入口至末次停机 7b+3 相容。任何失败叶净增 0。
- `seed_law` 按原生 `BitRace.run` 给出全 fuel 公式；截断、多余或其他非叶随机字从不返回合法结果，不把伪随机字当失败叶计费。若 p 为原树成功质量，H 为冷启动费用，K̄ 为含失败在内的原核全叶平均时间，则 `G=(H+K̄+p(7b+2))/p`。在 p>0 时严格上界 U 等价于 `H+K̄ < (U-(7b+2))p`。原生 D/E/F 交给已有 `Seeded` 契约；还必须由上游证明正向覆盖、成功字段合法且验算成立、反向可靠及统一时间界。
- 非空回归：从 n=3 的低位先行输入及空双栈出发，观察器只在 11 上抽一位，正面顺序写出 y=2,z=1（低位先行 0110），反面直接拒绝。生成首停 42/17，含失败的 G=59；同一验证器按位执行带进位加法，验此证书首停 48。少一 tick、非法随机字、和不符、证书过长均有负控。**明确证明 n=2 无覆盖**：有限示例不能替代通用 P0/P1，也未宣称全域准入或 E/F 速度。

## P0: checked dyadic periods and terminal residues

- Dot cloud Lean 4.36.0 strict compile EXIT 0 (2.6097 s); 11 declarations passed the axiom audit (only propext and Quot.sound observed). DyadicPeriod imports Init only. Source SHA-256: 5014c86d5cc0733655a2f131106db99b13f3d081391ea1c6450ccf2cbcf1143e.
- The bridge covers verified returns to one, dyadic starting values, and the canonical residue when n*q+1=2^t checks. For the all-ones modulus and base 2 the terminal residue is exactly 2^(2^b mod b). Reducing by n-1 without verifying a period fails already at n=15.
- Separate instruction-level simulation for the restricted all-ones input took 131905 steps at b=521 (prime) and 129636 at b=512 (composite). This is not a Lean clock or a primality test. The fixed-width four-track Montgomery experiment remains cubic. The 4423-bit stack-top lower bound only applies when every intermediate residue is explicitly materialized.
- The small-prime-peeling result from upstream R0394 retains the cubic term for r=b. Next: recognize a checked period cheaply and emit the residue for equally spaced input ones, counting every recognition and output operation. No all-domain correctness, primality coverage, worst-case checker time or expected generator time has been proved here.

## P0/P2: sparse-input terminal path and exact conditional handoff

- A primitive-operation simulation checked equally spaced 1 bits, computes a checked period and the terminal residue for base 2, and confirms the result with an independent arithmetic oracle. The cold-compatible simulated path preserves the original bits and finite view on misses, leading into the already-read ColdPair continuation without a second input read. Misses are not composite rejections. The simulated worst-shape strict threshold is 884 bits with that preservation enabled. This family does not cover arbitrary large primes.
- Dot cloud Lean 4.36.0 strict compile and the ten-declaration standard-axiom audit passed for SparseHandoff V1 (15.36 s and 1.67 s). It proves the counted view equivalence, conditional cleanup/flip and the exact remaining 4m+2b+2 ticks once the framed states and scan hypothesis are supplied. It does not construct the four-track prescan or prove the integrated frozen program, coverage, or clocks.
- The version of ColdPair needed by the research proof is not present at this research branch tip or in upstream R0394. The isolated proof and dependency sources are kept in the private recovery bundle, not added as a broken import to this branch. Recovery SHA-256: abe1bca36c67aea45c28f6cbf3537f2d8f08145bcdd9ea67669e3095a7edf064.
- Next: separate prime coverage, unconditional composite soundness and actual two-stack cost for a modulus-dependent certificate instead of further shrinking the sparse branch.

## P1: short-factor shape test for a genuine common local order

- LocalShape imports Init only. Strict Lean 4.36.0 compilation and the seven-declaration audit passed; only propext and Quot.sound appeared. Source SHA-256: f16be8d7cf2bb9815764a7ee62fdc0afe72c4cc2534c1d2c55c92b6bc09c5f8f.
- If n=rs is a proper factorization, E divides n-1 and r-1 for the same real factor, and n-1<E^2*(M+1), then r=1+E*u, s=1+E*v with u*v<=M. After removing their gcd, a primitive shape (a,b) forces (b-a)^2+4ab*n to be square. Clearing every primitive shape by an exact modular nonsquare excludes that factorization. Only the plus/plus direction is covered.
- The 12-modulus, M=16 candidate costs 174166 primitive steps on the measured worst-scanning 1024-bit input; it does not count obtaining the large E, the rest of the certificate verifier, or generator time. A separate bounded experiment shows better filter coverage with more moduli but no uniform prime coverage. The composite 294409 exposes the need for a single local factor rather than combining orders at different prime factors.
- Next: force a large local order cheaply enough with the true same-factor interface. The imported project-wide terminal machine theorem remains open. Private recovery SHA-256: 原校验值已省略.

## P1: two authenticated dyadic readings, one common factor

- SameFactor V3 imports Init only. Strict Lean compilation and audit of nine declarations passed. Source SHA-256: e75e66beb0c6fee01611e7253d9c48558b17eb3d5b583e3758cb2ff812e9262a.
- For authenticated readings z and y at positions i and i+t of the same squaring orbit, the stated coprimality, complement, and divisibility hypotheses give one prime factor p of n (via the minimal-factor property) for which both nontriviality tests and the odd-part period hold. This module does not yet connect that factor to the orderOf bound needed by LocalShape.
- The 61-bit control cost 983172 primitive steps with its actual 23+37 squares and 12-modulus tail. From already authenticated interleaved readings the measured tail was 2829; the conditional bound is 174b+87 including that tail, not the readout production, verification, or frame setup. Controls reject an unbound reading, the global -1, and nonunits; the odd-order lower bound additionally requires prime t.
- The usable next question is an honest low-cost source of the joint readings, or a genuinely cheaper way to prove large order. No whole-prime coverage or frozen time guarantee is obtained. Private recovery SHA-256: 原校验值已省略.

## P1: conditional prime theorem from a shared orbit

- OrbitOrder V2 passed the strict Lean 4.36.0 compile (2.90 s) and audit (1.42 s; eight declarations, standard three only). The research branch already has the exact SameFactor and LocalShape blobs; Mathlib lock fc4f59e577feb1a4956671bc04ac18aaaf8cd842 matches the verification cache.
- prime_of_orbit proves Nat.Prime n for authenticated dyadic readings z,y from the same base, coprimality, prime t>2, y+z=n with y>1, 2^(i+1)*(2^t-1) dividing n-1, and the explicit LocalShape clean-window bound. On the same actual factor, local_order gives order 2^(i+1) times the odd order of y, and rough_block yields the lower bound 2*t+1 for the odd part.
- The short-period trick for fixed base 2 cannot supply those hypotheses cheaply just by recognizing all-ones moduli: the two one-hot readings cannot sum to an all-ones input of width >=3. More generally an already-verified period must be at least as large as the order used by the shape cutoff. Neither a general way to choose the shape nor fast end-to-end authenticated reads is proved. Next: test whether several modulus-related readings can be coupled to one factor without opening a new algebraic ambiguity or spending the original chain time.
- Recovery SHA-256: 1f2365d2507c6f068380e0e11f389a6c343a0f8d00eb0ed5da32046adaabf21c.

## P1: shared support for several nontrivial order readings

- JointSupport V1 passed strict Lean 4.36.0 compilation and all four standard-axiom checks. It imports the exact SameFactor already in this branch. Source SHA-256: 4f82dc3b4f031abfb0e8deeb39ce029afaa12e4b74d35d0d1a6ae8e4a5fd20c3.
- One nonzero product of deviations, with the stated coprime return-to-one exponents, supplies a single prime factor on which all the linked deviations are nonzero. The two-term version is an equivalence. This handles repeated factors without factoring n in the test. Checking the two deviations separately is not enough, as the coupled arithmetic regression illustrates.
- The direct wide-orbit experiments remain too slow end to end. At 1024 bits the six-snapshot and recomputed-snapshot cold formulas are 667245664 and 508621996 steps respectively. The lower post-delivery tail number omits authentication and production of every input reading; it is not an end-to-end clock.
- Next test a general certificate structure whose evidence cannot split across prime factors but does not require six authenticated wide readings. No all-domain coverage or complete machine is claimed. Private recovery SHA-256: 原校验值已省略.

## P1: per-label valuation replaces a product bound in the sieve

- LabelScale is Init-only. Strict Lean 4.36.0 (2.62 s) and the audit of all nine declarations passed; no nonstandard axioms. Source SHA-256: 14783453a14ea4552262213851e289678b128b2089a97d5e98362d4ecacb5525. Recovery SHA-256: 2bf26f6d267da281445272221b72be7140eef60422b2576dfab80ca524b205bb.
- A common E dividing P and one clean label divides P/ell when ell^e divides P and does not divide that label. The split lemma derives the appropriate label under the explicit quadratic split and interval hypotheses. This avoids accumulating valuations across unrelated labels in the upstream RaceSieve product. No trace integration, all-domain coverage, or full frozen machine clock is claimed.
- Separately, the v2 instruction experiment for the restricted m=27 entrance took 12682 steps on the audited 1024-bit prime, versus 78184 for v1; the late-reject path restored the original input in 15755 steps. This is simulation, not a theorem about Replay.Code or about primality. The guard alone also admits some composites; it is only a precondition filter.
- Work in progress: prove the matching local order criterion with independently supplied short Dickson trace, including repeated-prime cases, and measure honest generation and the remaining positive-side exponent. Neither is covered by the entrance clock.

## P1: signed local periods and the primality endpoint

- SignedPeriod is Init-only. Strict Lean 4.36.0 (3.94 s) and audit of all ten declarations passed with no nonstandard axioms. Source SHA-256: 81d6d134513fc6096cc10647da8f4d02c642497f9d83f300db509d52f2626c63. Recovery SHA-256: 1e3d706027c128fc2ca80ba54a1b54ffa30e3493ab7a3f1d7a0feb01ab30bc19.
- For odd n and odd m in the stated range, if every prime divisor q of n is congruent to plus or minus one modulo m and n is strictly below (2m-1)^2, then n is prime in the Init-only divisor formulation. The module also proves the converse with the corresponding signed congruence on n. The strict endpoint matters: n=25 and m=3 satisfy the local congruences at equality.
- This is only the integer endpoint. It does not infer the local period or Frobenius sign from a trace, does not cover arbitrary n, and does not assert either frozen clock bound. The intended follow-on is to type-check the finite-field order interface and then account for the actual repeated modular cubing and certificate generation.

## P1: isolate a chosen prime factor for signed-period transfer

- QuietCrt V2 passed strict Lean 4.36.0 and eight declarations passed the standard-axiom audit. Its only project import is the exact SignedPeriod already on this branch. Source SHA-256: 01eca6005f4b3dabc41cc9ab36fd5608b09e488fe9e04e44b11e796258148a16. Recovery SHA-256: d03fd1acd94697f8f18908277de257173351d1e85c180e9195644e6982874064.
- For a specified bad prime q, the natural-number argument constructs an odd coprime cofactor r with 3^e dividing q*r+1; r has no prime divisor in the required signed residue classes. A suitable existential extractor on q*r must therefore return q. The module proves this transfer with its exact extractor premise and does not require q to be found by trial division.
- The cofactor exists only inside the proof; it is not computed by the verifier. Actual ZMod CRT glue and instantiation of the upstream Dickson-trace extractor are separate. No coverage, execution timing, or complete primality verifier is asserted here.

## P1: a checked generic CRT connector for a signed trace

- TraceCrt V1 passed strict Lean 4.36.0 and the audit of all six declarations, using the exact QuietCrt and SignedPeriod already in this branch plus Mathlib.Data.ZMod.Basic. Source SHA-256: 332d80d47064e4bcbf749cbc60fab2d023b197afc7ba0671b72c21453d68fa0d. Recovery SHA-256: 9152b6400587e5236715de6ba6baf0e3c7dbb969dbb53799bfd182cb65639ac2.
- This proves the CRT glue and transports a generic existential signed-order extractor to the universal factor condition needed by SignedPeriod. The former is explicitly passed as a hypothesis, together with naturality, the constant trace at 2, and the cubic rule at -1. The synthetic product modulus is used in the proof only, never by the verifier.
- The intended specialization to RaceSieveTrace was checked against the source signatures at main R0395, but not compiled against those modules. It is deliberately excluded from the checked source. No actual modular cubing cost, witness generator, global coverage, or complete clock is claimed.

## P2: native cold front end with an exact arithmetic-kernel handoff

- ProbeCold Model-only V3 passed strict Lean 4.36.0 (8.08 s) and 102 named declaration audits (46 theorems, 56 other declarations). It imports only the exact canonical BitRace.Model. Three local definitional interpreter facts follow the existing FirstHalt interfaces, without any ColdPair or Fuel dependency. Source SHA-256: b82b2f2d3d60225e24360facc4abe2c5e6afb1ff03442d5db888f9091b217044. Recovery SHA-256: eb2b8c0066d8fe641964c2c48ef5271f7939342f4ff298d01769c12e9be9fd31.
- For a ready bit shape, the scanner consumes the native input exactly once and reaches the supplied kernel with A empty and the four-track B frame. The exact prefix fee is b+22j+6, with no extra command between front and kernel. The Run equation holds at every fuel value and in both modes. It gives the exact first-halt relation; off-shape the rejection address is reached within 9b+6 and the halt costs one more (unread generating tape does not masquerade as a clean rejected result).
- Verifier budget reduces by the exact prefix. The retry inequality separately charges every attempted prefix, conditional on normalized leaves and verified positive success mass. The arithmetic-to-bit-shape equivalence, complete arithmetic kernel, global successful-generator coverage and frozen G/V deadlines are not claimed. E3 laboratory layouts give arithmetic comparisons but are not valid fast instances of the external kernel.

## P2: exact arithmetic domain for the native probe front end

- ProbeArithmetic V3 passed strict Lean 4.36.0 and all 61 named declaration audits (46 theorems). Its only project import is this branch's exact ProbeCold, which in turn imports its canonical Model. Source SHA-256: b9e945c61a6e7d8bc6b29176aaa584477f1a55a1cf33baf0c853748b5c867ca6. Recovery SHA-256: 95748b920dc391b25c7dcd79f82fb17e855eae9f837c1da14e87610f45eed6a9.
- exact_domain is a two-way statement: a ready frame of width j decoding Q exists exactly when j>=3, P=2^j, Q odd, P-1<=Q, Q+3<=P(P-1), and n+1=P(P-1)Q. The theorem includes an empty high block and either borrow. Both auxiliary and main small-divisor Clear conditions for this domain follow from the explicit size inequalities.
- routed passes the original unread tape unchanged with the exact four-track B frame, length 4j and decoded Q, after b+22j+6 commands. The other path is at most 9b+7 with its final halt, subject to the native unread generating tape semantics. The frame is not a primality result: the arithmetic domain includes composites. A real downstream order verifier and the complete frozen time guarantees are still separate.

## P2: native row transposition and paid branch handoff

- ProbeRows V2 passed strict Lean 4.36.0 and audits of all 59 named declarations. Its exact project closure is ProbeArithmetic, ProbeCold and Model already on this branch. Source SHA-256: f7f875de641aaaa9f16ed7c11923da4066ccf022a77cd3e3715c2c49343b6587. Recovery SHA-256: 1951c39207c5ddcc21b03cd5d10eea0bd972d66571216878a0b65c9c99a29209.
- In the ready arithmetic domain, each four-bit row is popped from B and a fixed list of L bits is written to A, in exactly (4+L)j+1 commands including the EOF branch. The bare layout is 8j+1 and the existing four 8-bit arithmetic records cost 36j+1. Both destinations of the residue/parity decision get the same emitted frame and original unread tape. They enter the actual configured addresses of the same external Code; both branches must pay their own remaining time.
- Under the integer Dickson recurrence, the mod 3 branch preserves the possibility of passing the two specified zero tests. It does not reject a number as composite; 4079 is an explicit prime that needs fallback. This is a scoped control and proof interface, not the full order evaluator or frozen whole-machine clock. A different putative faster transpose is not included.

## P2: noncanonical arithmetic safety bounds

- ProbeBounds V1 is Init-only. Strict Lean 4.36.0 (2.89 s) and audit of all 13 names passed. Source SHA-256: e3d26c0160c1c7798e4eaf26f4de711c1165351e1b705a18b880dcc9878727ed. Recovery SHA-256: 2736d6597c4cf16e3f6585be3d9c3c4dca1eefd590a8da2c4e1c6ab5bcbfae47.
- For representatives in [0,3N), the cross expression 2a+2b-z needs the full correction range -3 through 11. Both ends are tested by the formal examples. Under the explicit divisibility and radix assumptions, REDC is below 25N/16, and adding a canonical correction preserves [0,3N) and the expected scaled congruence. The theorem also bounds the corresponding terminal carry.
- The previously archived Python comparison omitted two negative quotients. A true prime and several other runs reached the missing case; a separate corrected simulation handled them without changing the already-defined reference traces on the comparison controls. This commit is the numerical invariant, not a proof of every corresponding byte-machine transition, an end-to-end time result, or a change to the archived simulator.

## P2: signed carry descriptors and one-pass quotient selection

- ProbeCarry V2 is Init-only. Strict Lean 4.36.0 (1.56 s) and all 31 named declaration audits passed. Source SHA-256: 9234333456564825b84e9e446938c775cf4027eedf0f06c80e056475515451c1. Recovery SHA-256: aa7c0a4ea87ef5362e79c024ec37ca908b566ea8a5ba1da905ea002788100fc1.
- The module proves the finite-width descriptor encoding is bounded and injective, signed carry transfer under arbitrary appended bits, clipping of the threshold, initialization at six bits, strip composition, and exact uniqueness of the winning quotient in the stated interval. The work addresses the mathematical state carried between the two scans.
- The fused warm-start simulator is separate. At the tested 100-bit input the verifier prefix takes 1536 commands, while two subsequent arithmetic layers take the complete test path to 536749 commands. No actual finite instruction-address linkage, cyclic p update proof, or whole-machine deadline is implied by the mathematics in this module.

## P2: exact duplex transfer across two original stack orientations

- ProbeHandoff V1 passed strict Lean 4.36.0 and audit of all 82 declarations. Dependencies are this branch's exact ProbeRows, ProbeArithmetic, ProbeCold and Model. Source SHA-256: a21a626c2b3210432a0f271bb71cf563480fe5ec305e90f567cfb750f7880455. Incremental recovery SHA-256: 原校验值已省略; complete recovery SHA-256: 原校验值已省略.
- The native duplex reads four physical bits and writes five on the first sweep, then reads five and writes nine on the return sweep. End checks are real op6 and op4, one command each, so it pays 23j+2. Together with the cold scanner it pays b+45j+8 exactly before the specified kernel address, with unchanged extra tape and empty A. Both physical layouts project to the original decoded Q and lengths 5j/9j.
- This is a generic finite-state interpretation and exact all-fuel connection. It has no specific p rotation or modulo-n quotient implementation and does not assert soundness or time for the supplied kernel. The prefix-room inequality includes an arithmetic allowance, not an implementation of additional input operations. Outside the local domain, the recognizer refuses rather than asserting a composite.

## P2: exact auxiliary-modulus rotation in the native warm pass

- ProbeRotor V1 passed strict Lean 4.36.0 and 46 named declaration audits using this branch's exact ProbeHandoff and DyadicPeriod. Source SHA-256: 7c1743bd6ad48f2296a73660dc37eabab0e704c2555ce1f8800f1ab8872c0e56. Incremental recovery SHA-256: 原校验值已省略; complete recovery SHA-256: 原校验值已省略.
- Within the exact ready shape the ninth output track is 2^(b+4) modulo (2^j-1); the finite five-bit phase closes and the first eight output bits per row are untouched. The native duplex mode, extra tape, kernel address and exact fee b+45j+8 are unchanged. The theorem includes short widths and empty upper strips; does not assume the auxiliary number is prime.
- The independent modulus-n remainder is not supplied by this result. Its four relevant tracks remain the prior emission; no complete arithmetic kernel or frozen clock follows.

## P2: four-band remainder invariant

- ProbeBands V2 passed strict Lean 4.36.0 and all 52 axioms checks. The source SHA-256 is 0396215e1ed77268a242d2ff2d1d4db548f8260778db1f31d0ce905dc5db4279.
- The four bands preserve the signed value: 32X minus qN equals the written lanes plus the final carry scaled by 2^(4j). For X < N < 2X, the finite quotient selection and zero final carry give the canonical remainder.
- This is an arithmetic contract for the ordinary residue lane, not its Replay.Code implementation or a clock theorem. The finite-control compression equivalence and the full post-kernel bound remain open.

## P2: synchronized trial descriptor compression

- ProbeCodec V2 passed strict Lean 4.36.0 and audits of all 37 named declarations. The source SHA-256 is 78a1074febf6846aabb93d12353a27839d5886da0d307a6dc208120fd99e3912.
- The short-prefix numerator and long-prefix threshold codes have the same action as the uncompressed descriptors on all legal carries. Synchronizing their length caps makes the finite representation fit in 3+12 per-slot bits, including 771 bits for one 64-slot input mode.
- A logical state encoding does not count control addresses or machine steps. This change does not yet connect the code to the high-scan EOF or certify the kernel clock.

## P2: native high scan quotient handoff

- ProbeDeck V2 passed strict Lean 4.36.0 and all 42 named audits. Its exact source SHA-256 is 22f63a8f0dc359834cee2f888930af9d233180c8e79e3248c633b8d60f82b3b0.
- The two seed cases share 48 trial slots, using 579 logical descriptor bits before outer control. The native B4-to-A5 scan hands off the selected quotient and initial carries at exactly 9j+1 paid commands, with no extra scan.
- This is a high-scan handoff and state-representation theorem. It does not establish the low-scan output values, control address cardinality for the whole machine, or the final runtime.

## P2: native cold-to-residues front end

- ProbeResidue V2 passed strict Lean 4.36.0 and all 24 named audits. The exact source SHA-256 is 4d7eb8a2fdef1c3ecc59e86c5c244d2d65193a67042438cf88d75bb9ff399571.
- For the proved input domain, the native run sends Q, the two canonical residues of 2^(b+4) modulo n and 2^j minus one, the selected quotient, and zero terminal carry to the continuation after exactly b+45j+8 paid instructions. The result holds for both modes and all fuels with the corresponding continuation equality.
- This closes the front-end interface, not the trace kernel, secondary-input consumption, general input domain, or complete prime-verifier clock.

## P2: finite-control lower bound at an empty cut

- ProbeEmptyCut V3 passed strict Lean 4.36.0 and all 36 named audits. The exact source SHA-256 is 38293c521d9d95ceb435575958d90b04ba39bff7fb801ef9a4b1b4422c2790e5.
- At an empty-stack cut with no unread input, deterministic native commands cannot distinguish two labels using the same PC. If the labels must be recovered after the prescribed 1280 paid instructions, their distinct outputs force distinct entry PCs. Applied conditionally to the 64-bit delayed-write schedule, Q alone needs at least 127 address bits.
- The proof does not establish that arbitrary schedules or all reachable states have this cut. The simulated delayed-write schedule motivates the hypotheses; a streaming alternative can avoid this exact cut, but its own state size and full runtime still require proof.

## P2: common-prefix lower bound for immediate band output

- ProbeBandCut V2 passed strict Lean 4.36.0 and all 46 named audits. The exact source SHA-256 is 7f4e60a162b54b257041f81aafa96f29024e6850f4cc63256e4227b3db570012.
- Native paid operations cannot see data below the protected common prefix. For the specified 192-bit hot inputs, distinct band labels force distinct immediate outputs during the prescribed 64 rounds of 20 reads and 20 writes. If the program provides these observations on the indicated family, it needs at least 2^314 control addresses.
- This excludes that particular immediate-write hot interface as a compact implementation. It does not establish that all those hot states can be reached at the fixed cold seed, or a lower bound for other stack representations or all schedules.

## P2: redundant-digit arithmetic closure

- ProbeRedundant V1, with only Init imported, passed strict Lean 4.36.0 and audit of 31 declarations in the allowed axioms. Source SHA-256: c70cfea8f4286b0562c1a816a7454892a78ef626759cb66956ca7c50c9aa22fa.
- The local redundant-digit step divides an even weighted sum by two with a one-neighbor rule and stays in digits 0 through 3. The odd-modulus step and six-candidate canonical projection follow under the stated numeric hypotheses.
- This is arithmetic only. Both stack directions, three cross-band reads, top padding, normalization instructions, and the complete verifier clock still require machine-level validation.

## P1: exact fixed-seed Mersenne auxiliary gate

- MersenneThree V2 passed strict Lean 4.36.0 and audit of 18 declarations in the standard axiom set. Source SHA-256: 7e8e86022062fac81e844f1a879d47ae24eb26b404360da872de16f1875072c3.
- For j at least 3, the zero at the prescribed iterate of the seed-3 trace modulo 2^j minus 1 is equivalent to primality of that Mersenne number and j congruent to 3 modulo 4. The proof uses the fifth cyclotomic quotient and order obstructions for each prime divisor; the recurrence interface is abstract.
- This theorem does not certify the specific native wrapper, the cost of deciding the gate, the main modulus test, or the full E/F clock.

## P1: necessary mod-five filter for the seed-three trace

- TraceFive V3 passed strict Lean 4.36.0 and all 18 audits. Exact source SHA-256: 891c2f0c66bb60b7d4b34546ec53cdf3fefbf32e491319b71d6c2e80469f0405. Its only repository import is MersenneThree.
- A true trace zero at any recurrence index for an odd modulus forces its class modulo 20 into {1,3,7,9}, including composite moduli and repeated prime factors. With the primary exponent and n congruent to 3 modulo 4 this gives n congruent to 2 or 3 modulo 5. Only for prime n is the reverse implication established at the primary index. The conjunction of both zero gates forces j congruent to 3 modulo 4 and Q congruent to 3 or 4 modulo 5.
- The filter rules out the fixed-seed branch when its condition fails, not primality or general acceptance. Passing it does not replace the two true zero gates or the other field. No reading-code or charged fallback guarantee is asserted here.

## P2: native paid streaming filter front end

- ProbeFive V2 passed strict Lean 4.36.0 and audits of all 58 declarations. Exact source SHA-256: ea162ba274a96a43bb150175e012948f44c64eace7c2b933cf5444e361a33843.
- A finite residue state updates only on each actual input bit. The guarded generator reaches the selected one of two native continuations at b+22j+6. The verifier reaches it at b+22j+39 with the exact 32 token bits and genuine EOF. Malformed secondary input reaches its own halt with the proved paid suffix. A successful generator leaves the original secondary stream intact.
- This module proves the reader, native routes and their exact prefix clocks. It does not provide a substantive continuation, a full fallback, or a verifier clock.

## P2: paid fork from the filtered native front end

- ProbeRelay V1 passed strict Lean 4.36.0 and all 26 named audits. Exact source SHA-256: 82c9c1851cc8c4b6cd52be53ee861959f0c2049a8e812ce69c99a553e75f78a0.
- The filter-failing route supplies B4 at b+22j+6; the passing route supplies B9 including both proven residues at b+45j+8. Verification pays 33 further input steps in both cases. The break-even criterion compares the supplied kernel clocks: d4 < 23j+2+d9.
- The concrete trace zero conditions imply that the fixed-seed route passes this filter; a passing flag is not an acceptance test. Kernel implementation, meaningful fallback and the complete E/F clock remain outstanding.

## P2: paid terminal judge for resident B14 values

- ProbeJudge V2 passed strict Lean 4.36.0 and all 83 audits. Exact source SHA-256: 0bb6307fb6f085b79c14689c72fb331f9549b12e16fd8d19802e8fe460582207.
- Given truthful canonical resident values the first native gate checks Y nonzero and T zero in 56j+2 charged steps and preserves the established B14 frame for the continuation. The terminal Z check takes 14j+2 steps; successful G additionally writes exactly the fixed 32 token bits. The clock includes its real halt.
- The premise requires a producer of correct resident values. The replay case at 1287 shows that substituting a forged terminal Z can pass, so nothing here allows verifier-provided or arbitrary stack fields to stand in for the recurrence. A native producer, whole-domain fallback and final clock are still distinct tasks.

## P1: independent trace certificate on the fixed Q=P+1 family

- FreeTrace V3 passed strict Lean 4.36.0 and all 12 audits. Exact source SHA-256: bef8328e56366302d3aa2419f20ef059e7a190937cf95929543bb14e7bf26e16, with MersenneThree as its only project import.
- For j at least 3 and n=2^(3j) minus 2^j minus 1, a supplied x whose trace reaches zero in j minus 2 iterations certifies n prime. The proof examines the two Frobenius signs of an order 2^j unit in a quadratic quotient, then rules out both signed factors without assuming the quotient is a domain.
- Shape checking is essential: the test trace has a zero for composite 391 if the shape is omitted. The experimental certificate format is permitted by the arbitrary bounded Bits length, but this lemma does not prove G success/averaging or V time for this or other families.

## P1: exact trace-certificate equivalence on a linear Q window

- TraceWindow V1 passed strict Lean 4.36.0 and all 10 audits. Exact source SHA-256: bda7cfe9519ece7f0ef1283d6372a0fd98460b15636548f3afbc6255be571d2b.
- If j is 3 modulo 4, Q is 3 or 4 modulo 5, 2Q is at most 3(P+1), and n+1 = P(P-1)Q, then n is prime exactly when an independent trace witness reaches zero at the prescribed iteration. For primes the witness is the explicit projection of seed 3. Neither odd Q nor prime P-1 is required.
- The archive preserves the computation at composite 22644607 when the window is removed. The proof gives the witness, not a charged implementation of its production or verification, and has no complete E/F claim.

## P1: rigorously shifting trace layers to the generator

- TraceShift V1 passed strict Lean 4.36.0 and audits of all 9 declarations. Exact source SHA-256: ec0336794e14c99535a9e68adf639523d701a780a2ccf68ca6d8d804fa022d56.
- In the original sparse Q=P+1 family one may split P=A D with A=2^a and D=2^d. Under 6d+1 <= a the independent order-A trace condition still suffices; the guarded choice d=floor((j-1)/7) includes small j and the arithmetic boundary. The handoff identity moves d trace layers to the generator while preserving the final trace.
- The proof does not save those layers in the generator. The archive records counterexamples to over-shortening. It does not establish a full E/F clock or replace fallback for other shapes.

## P1: second divisibility lift for the sparse trace certificate

- TraceSecondLift V2 passed strict Lean 4.36.0 and audits of all 22 declarations. Source SHA-256: 66baa3c2a2ef38c7b935954d7ecbc41363a838ecd711039f377e54cc32e6efdf.
- In the same sparse Q=P+1 family a second divisibility lift proves the sufficiency of the independent field under A>=4D^4, giving the guarded d=floor((j-2)/5). The equality case is included, with a separate D=1 fallback.
- This moves trace iterations between verifier and generator, not out of the combined machine. No end-to-end E/F instruction budget or all-domain fallback follows.

## P1: fixed-trace certificate on the h44 family

- ProbeFortyFour V1 passed strict Lean 4.36.0 and standard-axiom audits for 23 declarations. Source SHA-256: 004a8e16e3ff006a9b6d309116e55ba31dc4536e5a5941bb1ac2620f9013ffeb.
- For P=2^j with even j>=10 and n+1=P(3P+1)(3P+89), the fixed T=4 full zero gate is equivalent to primality, without assuming 3P+1 prime. The finite low-degree boundary and large-j square gap are separated. A separate implication gives the fixed trace for prime n congruent to 7 modulo 24.
- The 94-bit primitive-replay example required G=27,246,991 and V=27,246,992 steps. This arithmetic result does not meet either clock or cover all-domain E/F.

## P1: shared-trace joint support

- TraceMeet V1 passed strict Lean 4.36.0 and standard-axiom audits for 12 declarations. Source SHA-256: 6f4e87e9131e49dafa832771a72887d8bafd6f4cddfff41de70711b1257860ad.
- With the same T and the already computed top trace, the observable sum is the product of two drops. A nonzero joint observable pins both drops to one actual prime factor, including repeated factors. The final signed-window theorem still assumes local divisibility and height bounds and two nonsquare tests.
- Composite split-support controls 32759 and 7139 reject in the primitive replay. The increment is zero only relative to the same padded layout; relative to the compact layouts these controls cost 9,216 and 6,624 additional steps. The top trace, generator and full E/F clock are not supplied for free.

## P1: derive the E3 signed local order inside the proof

- TraceCouple V1 passed strict Lean 4.36.0 and standard-axiom audits for seven declarations. Source SHA-256: 7899250f93eb5a32c87c605a0e13f753a037a4c9946695276b8a54f3d735b154.
- Under the same-trace top and joint gate, coprime block-divisor lower bounds, signed-window height, and two nonsquare checks, the shape-specific sufficient criterion no longer takes the prime factor, sign, or local order as supplied data. The proof constructs a gcd inside the selected local algebra.
- That existential gcd is not an implemented extraction procedure. The shared top, general seed generation, fallback, and all-domain exact clocks remain outside this result.

## P1: fixed rational trace branch selection

- TraceSeven V1 passed strict Lean 4.36.0 and standard-axiom audits for 12 declarations. Source SHA-256: e74b9c95390201d8977d73adffbc40117c70b4ec3e15245ef8b7a1ed6b3b2bdc.
- Under the fixed 7T=-13 congruence, the mod-7 guard, unit joint observable, and the original signed-window hypotheses, the alternate zero branch is excluded at a selected prime factor. This is not a replacement for arbitrary T or the window.
- At 65 bits the guarded primitive replay reduced 22 cross-products and ran in 1,535,229 successful steps, with 1,546,572 for the worst found rejection. The frozen verifier budget is 2,145. The number of full-width doublings and the all-domain generator are not solved.

## P0: alternating W3 Montgomery sweeps (primitive replay)

Across the same 101-bit odd modulus, the same field, R=2^101, and three X -> X^2-2 iterations, the ordinary interface charges input, both domain conversions, per-layer correction, restoration and the final halt. Fixed CIOS / one-way W3 / alternating W3 use 763780 / 357982 / 317539 steps; the same-R encoded interface uses 497138 / 91340 / 50897. Maximum live stack positions are 404 / 430 / 463. Real cached low bits and one redundant bit per digit let the high-direction sweep compute one digit round rather than merely transfer it. All three mathematical squarings are still performed. Tests include 2728 small-field inputs, 450 additional widths/cases, malformed field lengths (403/407 rejection steps), true EOF, and corrupt-cache/erased-redundancy controls. These are primitive simulations with no complete address table, G, E/F bounds or lower complexity order. Replay bundle P0-Paired-REDC-dual-stack-v1.zip SHA-256 f88aa5bb178e5af799b01f26e725a5fb1c5e732c4a82430007cfb5ded50f9a07.

A separate cross-layer lattice representation is algebraically valid with the public (0,n) corrector; the three bilinear images alone have the wrong index for nonunit or zero x. Restoring a short basis by the tested binary half-row method costs 2568128 primitive steps over three real 101-bit layers before products, balance and output. It was retired on this implementation's measured cost, not as a lower bound for all basis updates. Replay bundle P0-Graph-lattice-decisions-v1.zip SHA-256 88fa2e0cb85b7f9b36691724f8a9aa3d076bc0b8143aaa70ac757a65084e3420.

## P1: fixed-trace common-sign factor criterion

TraceCommon V1 proves a sufficient primality criterion for the fixed congruence 7T+13=0, P=2^(k+2) dividing n+1, a folded zero, and the narrow signed window with both nonsquare guards. For each prime divisor, a primitive cube root and the quadratic trace share the Frobenius sign; the folded zero forces P to divide the signed exponent, and the common sign yields the stronger congruence modulo 3P. No oddness condition on d or auxiliary unit/gcd gate is needed for this criterion. It does not imply that only the unshifted branch vanishes.

Lean 4.36.0 strict and separate audit both exit 0. All 11 audited declarations use only standard axioms. In a 65-bit primitive local replay at the same R, removing the old unit-check and extra rail changed 1535229 to 1392474 steps; the tested d is 2^(2t)-1, and that replay excludes the two nonsquare tests, window checks, generation and all-domain fallback. This is not a complete E/F clock result. Recovery ZIP SHA-256 a6ef739327cefd743baa0d12807175f38a7119637146aaee237d92223f16a387.

## P1: restricted free-fold short certificate

FreeFold V2 proves a sufficient criterion restricted to P=2^a, B=4^t, a,t at least 2, f in {1,5}, fB<27P, and n+1=fP(B-1). It excludes the f=1 exception B=2P and the f=5 exception P=4,B=16; the two explicit controls 119 and 299 show why the exceptions matter. An actual short dyadic X with ladder zero suffices under these hypotheses. There is no claim that a cheap generator produces X; witness projection, success rate and E/F remain separate.

Lean 4.36.0 strict and independent audit both exited 0 (10 audited declarations, standard axioms only). The recovery archive preserves the earlier strict failure and narrow proof correction, the successful receipts and arithmetic controls. Recovery ZIP SHA-256 5d64e53feef503e9faa225f339236238ad75dbc539af6d968f700bf6b733442a.

## 2026-12-15: FreeCubic V2 (P1; verified restricted terminal test)

On the shape n+1 = 2^a f (4^t-1), t >= 2, f in {1,5}, choose A = 2^h with 2 <= h <= a and n+1 <= A^3; retain B != 2P for f=1. A genuine zero after h-2 trace updates on the supplied X then certifies n prime. The proof excludes a signed factor pair given even one qualifying prime factor. This is a sufficient condition on this shape, not a generator or an all-domain E/F claim.

Lean 4.36.0 strict exit 0 (6.657 s, 2,272,356 KiB peak); independent audit exit 0, 23/23 standard-only. Source SHA-256 2f9c8f6b662c1063dd9d9e36d725f5993cec88cbbfe40025a5fd39c4ad563af3. Recovery ZIP SHA-256 a2a5ed758a2ee6626cc6dca7636741052184cfacac2bdf612ea77809196a1a93. Project predecessors are FreeTrace and MersenneThree.

Separate arithmetic replay: on the 65-bit prime the validator needs 20 squares instead of 38, but advancing the old generator trace costs the other 18; this is not an end-to-end gain. At 959, a shortened check or low-bit midpoint can accept a forged trace; a fixed linear combination of residuals is also insufficient. These experiments are not Lean declarations in this module.

## 2026-12-15: HexSelfProjection V2 (P1; short joint top check)

In the norm-one multiplicative subgroup with the three-cycle action sigma, set m=2t+5, u=t+4, A=3(t+2)^2+(t+2)-1 and b=2m. For L=A^2+A*b+b^2 and b*n=A+k*L, with gcd(b,L)=1, write Y=X^u*sigma(X)^m. Checking Y^u*sigma(Y)^m=Y is equivalent to X^L=1 and X^n=sigma(X). The module proves the positive-power identities and the m=5 instance; it only imports Mathlib. Unlike the existing projection statements that assume a paid top check, this specializes the two relations to the same short comparison.

Lean 4.36.0 strict exit 0 (3.269 s, 1,749,900 KiB peak); independent audit exit 0, 9/9 standard-only. Source SHA-256 85df91a7f070ba6e3d0cfbfebaf8328cdd07c3c77dfff4d7a3527fa614bf3a95; recovery ZIP SHA-256 原校验值已省略.

The separate finite-ring replay verifies that nonzero tests can come from different prime factors; the product (Y-1)(Y-X) must test nonzero on a common component. That replay and the F0 layering argument are not Lean declarations here. Neither finding supplies an all-input witness generator, sufficient primality criterion, or double-stack clock.
