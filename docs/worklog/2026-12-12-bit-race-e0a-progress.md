# E0a 快速素性判据研究进展

母题为 `L-prime-certificates-faster-uniform-bit-race`。只同步研究摘要，区分已写入 Lean 的结果、待验证推导和整机时限。

## 2026-12-12 19:55

**尚未覆盖全部充分大的输入。** 本地研究提交 `R0134` 给出了部分阶判据、两字抽样和重试预算归约。本次核对了研究对话及该提交的文档与文件清单，未独立重跑 Lean。

- 在已知满足门槛的阶 F 且 n = Fu + 1 时，`prime_iff_packet` 将素性检验拆成阶验证和小因子排除。一般情形仍需对 F 的每个不同素因子分别做互素检查。
- `failure_count` 与 `Sampler.near` 用于估计抽样失败和重试开销。短底数仍需投影成阶元，再验证阶。两次模幂的指数位数之和接近输入位数，尚无整机最坏耗时保证。
- **待形式化的简化**。若 q 已认证为素数，n = qu + 1，且存在模 n 的非平凡 q 次单位根，则可寻找一个素因子 d，使该根模 d 仍非平凡。此时 d 和 n/d 都模 q 余 1。若 n 合成，较小者不超过 √n。下一步核对排除包能否覆盖该因子并省去 gcd，单独核算 k = 2 的无包情形。
- 仍需解决大素数阶的获取和认证、缺少适用大阶时的素数覆盖，以及合数走到最后一步才拒绝的费用。

## 2026-12-12 20:27

**可复用的成果。** 素数幂阶的可见性已接入 E3 判别式。奇数重放树把读入、失败叶和复制费用纳入成功质量条件，单宽乘积轨迹增加溢出检测。仍需在全部输入上给出获取、认证阶和后续计算的总步数界。

**本轮源码。** 从 R0257 同步到原路径。入口为 BitRace/EF/Criterion.lean，子模块在 BitRace/EF/Criterion/。依赖包括 BitRace/EF/{ReadCost,VerifierSplit}.lean、BitRace/Speed.lean、BitRace/ReplayRace.lean 和 BitRace/Replay/，包含与 E3 共用的 Composite/Structure.lean。共 59 个新增或修改的 Lean 文件，另同步 lakefile.toml 的入口声明和 tools/bit-race-d3/{audit.py,check.sh}。可在云端用 bash tools/bit-race-d3/check.sh --replay 复核。

**验证边界。** 研究记录报告云端整包审计覆盖 102 个模块、3208 个声明及 103 项重放。本轮核对了依赖和提交内容，未另行重放。后续 320 位试验中，素数通过，半素数与素数平方均在阶检查后被完整排除包拒绝。一般合成阶汇总 gcd 的新推导和试验脚本尚未纳入本次固定版本，待提交后核对。下一步需核算各次幂及获取阶的代价。

## 2026-12-12 20:57

**可变阶判据。** R0188 允许阶随随机字改变，证明了素数上的覆盖、剥除算法和失败重试界。覆盖结论仍需配合限时实现。获取分解、求阶和认证的费用尚未解决。

**源码与核对。** 更新 BitRace/EF/Criterion.lean 及 tools/bit-race-d3/audit.py。新增 BitRace/EF/Criterion/ 下的 Binary、Coverage、Decision、Executable、LargeOrder、Late、ProductBudget、Strip、Tolerance、Universal、Wide 模块和 tools/e0a/ 下的 audit_cases.py、experiment.py、packet.py、reached.py。研究记录列出云端构建 231 项、审计 113 个模块与 3404 个声明、重放 114 项。本轮仅核对版本和依赖。合并后在云端先运行 bash tools/e3/check.sh 构建额外模块，再运行 bash tools/bit-race-d3/check.sh --replay，后者会遍历 Composite 目录。

**下一步。** 研究对话报告 2048 位空栈整数乘积用 2161286 步，低于该样例预算 2804028 步。此数不含完整模乘。后续交错约化与回程移位需合并计时，相关研究尚未纳入本次固定版本。

## 2026-12-12 21:27

**蒙哥马利模乘。** 对奇数 n、固定块宽 K 和 N 个块，令 R = 2^(KN) ≥ 4n。给定交错帧且 x,y 均小于 2n 时，机器用 (16K+8)N²+4N 步交付满足 Rz ≡ xy (mod n) 且 0 ≤ z < 2n 的结果。费用包含约化，未含装帧、后继停机和尾检。固定 K 时，若模乘次数随位长线性增长，总费用仍是三次量级。

**版本与验证。** 从 R0096 更新 BitRace/EF/Criterion.lean 及其同名目录下的 Guarded、Product、Roundtrip、Sweep，新增 MontBack、MontDigit、MontFrame、MontLive、MontPass、Radix、Tags、Wiring。同步 tools/bit-race-d3/audit.py 和 tools/e0a/machine.py。研究记录报告云端构建 247 项，审计 121 个模块、3588 个声明和 8 条独立定理，122 项内核重放通过。本轮只核对源码与记录。

**下一步。** 研究对话报告分治共享幂的判定等价性已通过 Lean 核验，前提是给定已认证的含重数因子表。该版尚未纳入本轮固定提交。仍需计入取得因子表及执行全部模乘的成本。

## 2026-12-12 21:57

**共享求阶与连续模幂。** 给定已认证的含重数因子表，二叉分治法可以复用子树的幂检查。连续模幂已有固定控制表和预装双栈下的精确计时。因子表的生成、认证和装载仍要计费，模乘次数界不能直接充当整机步数界。

**源码与验证。** 从 R0097 更新 BitRace/EF/Criterion.lean、tools/bit-race-d3/audit.py，新增 tools/e0a/shared.py 和 BitRace/EF/Criterion/ 下的 Align、Balanced、Chain、ChainBudget、Circuit、Resident、Schedule、Shared、SharedBudget、SharedTest。云端记录列出 267 项构建、131 个模块和 3885 个声明的审计、132 项重放及 64768 次算法对照。整段法仅做 Python 对照。合并版未独立重跑，执行全目录重放前需在云端先运行 bash tools/e3/short.sh 构建新增模块。

**后续。** 研究对话报告短字成功率证明已覆盖 2048 位输入，此时使用 769 个随机位，失败比例至多 1/16384。尚未纳入本次固定提交，后续须核对装载、重试以及主输入 n−1 的分解代价。

## 2026-12-12 22:27

**短字与整段求阶。** 对位长 b ≥ 2048 的素数，取 w = 1 + ⌊3b/8⌋。将 w 位字单射到正整数 x < 2^(w+1)，再乘固定单位并模素数约化，LargeOrder.test 的失败率至多 1/(8b)。2048 位时只需 769 个随机位。支付重试仍要求成功叶与失败叶各自满足费用条件。

**同步和验证。** 从 R0087 按原路径同步 BitRace/ShortRace.lean、WordMachine、Order 系列、Generator、Budget、Handoff 及 BitRace/Replay/ 下的扫描与预算依赖，更新 BitRace/EF/Criterion.lean 和同名目录下的整段共享、短字计数模块。同步 lakefile.toml、tools/bit-race-d3/{audit.py,check.sh}。云端记录为 359 项构建、177 个模块及 5029 个声明审计、178 项重放通过。合并版未独立复跑。全目录重放前应在云端先构建 E3 新模块，可用 bash tools/e3/gap.sh。

**另一路线。** 研究对话报告单模数的 decidePrime_iff 和 factored_iff 已严格编译，后者认证小素模数 r 和 r−1 的分解以绕开 n−1 的分解。选模、行数与写栈费用待测，相关实现未纳入本次固定提交。

## 2026-12-12 22:57

**单模数判据。** 小素模数 r 及 r−1 的分解可由程序认证，求阶无需先分解主输入 n−1。大输入在相应范围、互素和阶条件下可省去独立试除与完全幂检查。2048 位样例仍有 351765 行，完整写出一行需 723052544 步，已超过 2804028 步预算。下一步评估压缩表示，后续试验尚未纳入本轮版本。

**源码与验证。** 0809386 更新 BitRace/EF/Criterion.lean，新增同名目录下的 Hexagon、Single 系列和 Smooth 系列。同步 lean/Conjectures/PrimeCertificates/UniformPairResearch/ 的 SharedPowers、SelectModulus、BalancedOrbit、SingleCriterion，以及 lakefile.toml、tools/bit-race-d3/{audit.py,check.sh} 和 tools/e0a/single.py。云端记录显示 385 项构建、193 个模块和 5472 个声明的审计、194 项重放通过。脚本另运行到 --stop 768。本轮核对版本和依赖，未重跑合并版。全目录重放前应先在云端构建 BitRace.Replay.Composite.SquareBudget。

## 2026-12-12 23:27

**认证复用与压缩限制。** Memo.test 与 Prefix.test 逐输入判定一致。缓存所有保留项时每个因子至多认证一次，读取请求、检查整除、查询缓存和更新乘积仍要计费。单模数路线证明了固定大小且可独立解码的局部块编码会超时，结论不涵盖依赖任意上下文的压缩方案。

**本轮源码。** 从 R0065 同步 BitRace/ 下的 PrefixOrder、PrefixRace、ShortOrder、SquareOrder，BitRace/Replay/ 下的求阶、覆盖与缓存依赖，以及 BitRace/EF/Criterion.lean 和同名目录下的 RowCode、RowCost、RowPrefix、RowSigned。同步 lakefile.toml、tools/bit-race-d3/{audit.py,check.sh}、tools/e0a/{prefix.py,row_cost.py}。与 E3 重合的 Composite 模块内容一致，沿用原件。

**验证和下一步。** 云端构建 445 项，审计 223 个模块和 6323 个声明，重放 224 项。本轮未重跑合并版，执行全目录重放前需在云端先构建 E3 的 GapPlan。研究对话报告正负根、平移差值与提前判零的新判据正在核算短字成功率，尚未纳入本轮提交。下一步检查放宽余因子限制后的失败率与最坏耗时。

## 2026-12-12 23:57

**两种回退的共同限制。** 研究对话报告交叉证明已通过内核重放。存在任意大的模 8 余 3 的素数，能漏过双向二幂快捷分支。即使免费选择较快的一支，逐项试除窗口和显式写出单模数中间行在同一族输入上仍会超时。该结论针对这两种具体实现。61 和 181 模 120 同余，首个乘积候选的筛选结果却不同，需进一步检查筛选所需的信息。

**同步范围。** 本轮固定提交仍为 R0065，已共享文件无变动。新证明与正负根模块尚在工作区，未上传。待固定版本后再核对依赖及验证记录，尤其是 E3 的正负根交叉入口。

## 2026-12-13 00:27

**正负根判据与双向二幂。** R0127 接入正负根 Lucas 判据、提前判零、定长余数监测及两种回退共同超时的证明。按需对照覆盖 64080 条有限轨迹，不能据此推断大素数的成功率。研究对话另报告，在入口条件成立时可用一次六分之一幂和至多一次平方替代开头的两次请求。该融合尚未纳入固定版本，平方、比较、搬运和成功字比例仍需核算。

**本轮源码。** 更新 BitRace/PrefixRace.lean，加入 BitRace/EF/Criterion/SingleDyadic.lean、BitRace/Replay/ 下的 Signed、Mirror 系列及相关依赖、lean/Race*.lean 共 18 个外层模块，更新 lakefile.toml 与 tools/bit-race-d3/{audit.py,check.sh}。云端记录显示 515 项构建、258 个模块与 7526 项声明审计、259 项内核重放通过。本轮未另行构建合并版本。

**独立核验。** 同步 tools/e0a/ 下的 peak_paths.py、lucas_bridge.py 和 BandEscape.lean。后两者分别依赖主仓 R0101 的 tools 目录与 R0064 的 RaceBandClock 依赖链，需独立提供，未并入默认构建。

## 2026-12-13 00:57

**三元积与认证余因子。** 在标记抽样树和相应覆盖假设下，p−1 的分解允许保留的余因子上界从 2^⌊b/256⌋ 提至 2^⌊b/4⌋。仍须取得其余因子并可靠认证。ReuseBill 排除了满足特定逐步写回费用假设的普通加法链实现，未排除隐式余数或融合算法。

**源码与验证。** 从 R0110 同步 BitRace/ 下的 CompletePrefix、FrameGuard、GuardMachine、MarkedOrder、PrefixRace、RawOrder、ReuseOrder 及 BitRace/Replay/ 下的抽样、复位帧、按需复用与三元积模块。更新 lakefile.toml 和 tools/bit-race-d3/{audit.py,check.sh}。BitRace/Replay/Zero.lean 改为导入已共享的 tools/e3/Zero.lean。云端记录显示 591 项构建，296 个模块的 8407 项声明与 8 项冻结一致性检查、297 项重放通过。本轮未重跑合并版。

**后续。** 研究对话报告在满足新进位条件的稀疏族上，少取 43 + 13·size(b) 层二幂时，实际短字的总失败比例仍小于 1/(2b)。首次投影的指数仍接近 b 位，需核算迟失败路径。此推导不在本轮固定提交内。

## 2026-12-13 01:28

**融合前两次请求。** 在满足入口条件时，因子 2、3 的两次通用幂请求可改用一次六分之一幂和至多一次平方。Sixth.equivalent 证明任意后续请求表的最终判定不变。真实标记字已接到两侧三幂证据和受限窗口分支，仍需证明取因子可靠并给出逐路径整机耗时。

**源码与验证。** 从 R0019 更新 BitRace/PrefixRace.lean、lakefile.toml、tools/bit-race-d3/audit.py，加入 BitRace/Replay/ 下的 FrameAware、FrameDigest、FrameTags、FrameWatch 和 Six 系列，以及 lean/ 下的 33 个 Race 模块，覆盖双向窗口、三幂提升及跨侧判据。研究记录显示云端构建 685 项、审计 343 个模块的 9454 个声明、8 项冻结一致性检查和 344 次重放通过。本轮未独立重跑合并版。

**后续。** 研究对话报告单次投影与回验已接入标记字，失败率小于 1/(2b) 仅适用于满足分解、立方界和深度条件的素数。新程序需要重新计时，待固定提交后同步。

## 2026-12-13 01:57

**稀疏进位与四位检查。** 在新的同宽列布局上，读取四位即可决定是否放行。拒绝用四步，放行用八步并恢复原栈。后继无需再读选择位。整机必须实现这一布局，不能直接沿用任意旧帧。稀疏输入和单见证分支仍需核算首次投影、末次回验与例外叶费用。

**同步与核验。** R0034 更新 BitRace/CompletePrefix.lean，加入 BitRace/ 下的 CarryRace、ExactRace、FixedFraction、RequestBarrier 和 BitRace/Replay/ 下的进位、门禁、重试及计时模块。同步 lean/ 下的 Lucas、RaceBatch、RaceStrip 系列，lakefile.toml、tools/bit-race-d3/{audit.py,check.sh}、tools/e0a/carry_window.py。云端记录为 807 项构建、404 个模块的 11113 个声明、8 条冻结核对和 405 次重放通过。本轮只核对源码与验证记录。

**后续。** 研究对话报告在 n−1 = T²v 且 v < T 的条件下，首投影指数 Tv 至多有 ⌈2b/3⌉ 位，含前筛的失败率小于 1/(2b)。双轮合并后的回验和换帧仍需计时，后续实现尚未纳入本轮固定版本。

## 2026-12-13 02:27

**双投影与取因子。** 研究对话报告，即使模数含重复素因子，网格中的两项迹差也可相乘为零。该引理仍需接入完整判据。两版分流均读取随机字低三位及列标记，新版以零为目标，能在第 2、3 或 4 步拒绝。下一步核对取因子程序能否直接沿用此布局，避免转换栈帧。

**同步范围。** 本轮本地提交仍为 R0034，远端已含相应成果。FactorRace 和取因子、计时模块尚在暂存区，未上传，也未将研究对话中的单项验证视作整机复验。

## 2026-12-13 02:57

**固定素因子提取。** 从恢复帧出发，机器能取得预定素数的全部重数，按成对幂块分出平方部分，再比较并复位。仍须解决长模幂耗时和不符合分支条件时的通用后继。研究对话报告普通二进制展开并逐次支付扫描费的实现有条件下界，不能将它推广至任意实现。下一步检查短底数抽样能否在标记、缩放和重试后保持成功率。

**源码与验证。** 从 R0072 同步 BitRace/FactorRace.lean、BitRace/Replay/ 下的 Factor、Half 系列及 SquarePart、SquareRate，lean/ 下的 LucasPair、LucasRise、LucasSweep、LucasWatch 和 RaceDuo 系列，以及 lakefile.toml、tools/bit-race-d3/{audit.py,check.sh}、tools/e0a/factor_frame.py。云端记录显示 877 项构建、439 个模块的 12117 项声明、8 条冻结核对及 440 次重放通过。本轮未另行构建合并版本。

## 2026-12-13 03:27

**F 端门禁接口。** OctantLink.selection 证明 Octant 与 Eighth 对每个输入选中相同的字，目标可依赖模数最低 K 位。只有在编码兼容且共用同一后继时才可直接比较时钟。两种门禁只执行一种，旧布局若需转换须计费。Half.Selected.trial 从五轨恢复帧提取预定素数的成对幂。

**计时边界。** 在 K ≥ 16384、M ≥ 8K、b ≥ M 等原条件下，公共制证费用 H 满足 103H ≤ b²。到达且选中的奇合数路径仍须逐字证明 H + T + 9 ≤ V(b) + c + ℓ，其中 ℓ = 1 + ⌊3b/8⌋。T 包括门后取因子和后继的全部实际操作，前端与门禁各计一次。双投影的末次互素检查可省，真实长模幂、取因子与认证的完整时限仍未解决。

**源码与验证。** 从 0874438 同步 BitRace/ 下的 OctantJoint、OctantRace、BoxRace、CutRace、SignedRace，BitRace/Replay/ 下的门禁、双投影、重试及计时依赖，lean/ 下的 LucasBridge、LucasCut、LucasPair 与 RaceCover 系列，另更新 lakefile.toml 和 tools/bit-race-d3/{audit.py,check.sh}。云端记录为 985 项构建、493 个模块的 13233 项声明、8 项冻结核对与 494 次内核重放通过。后续部分分解版本待固定提交后核对。

## 2026-12-13 03:57

**选中类抽样。** Focus 在五次模乘前改写随机字的低三位，使样本均匀落入由模数最低块确定的目标类。前筛使用改写后的标记数和缩放底数。原字长版本已接入真实重放和重试。任意短字的计数结果仍需与对应装载器和后继的实际耗时相结合，尚无覆盖全部输入的达标实现。

**源码与核对。** 从 R0258 同步 BitRace/FocusRace.lean、BitRace/Replay/ 下的 Focus、Cover、Root、Solo 系列与 CacheBill，lean/ 下的 RaceSolo 系列及 LucasBridge、LucasCache、LucasCut、LucasLocal，另更新 lakefile.toml 和 tools/bit-race-d3/{audit.py,check.sh}。云端记录为 1063 项构建、532 个模块的 14037 项声明、8 项冻结核对和 533 次内核重放通过。本轮未独立重跑合并版。

**后续。** 研究对话报告固定控制表可生成 1 + C·s² 位，其中 s 为输入位长 b 的二进制位数。正在用整数高次矩界进一步缩短随机字。这部分待固定提交后再核对。

## 2026-12-13 04:27

**与结构筛的兼容范围。** R0258 的 Focus 先改写低三位，再用新标记数进入五次模乘前筛。E3 的 fuse_auto 已证明可在恢复五轨帧时同时检查原比较和 360 种块长。要沿用这一结果，必须在相同布局下使用改写后的标记数，并核对后继入口。尚未将该扫描替换进 Focus.Engine，不能直接扣除一次往返费用。

**抽样器进展。** 研究对话报告云端测试了 66658 条轨迹。131072 位样例中，统一抽样器连同装帧和前筛每次制证节省 7985763 步，仅算至后继入口。下一步对同一输入核算底数 2 预检和后续投影实际执行的操作。本轮固定提交仍为 R0258，抽样器草稿尚未上传。

## 2026-12-13 04:57

**短字抽样已接入实际双栈前端。** 令 s 为位长 b 的二进制位数，固定控制表读取 1 + 3s(s+1) 个随机位。要求 b ≥ M ≥ 8K、K ≥ 16384，预置素数 q ≤ 2^64。若素数输入满足 n−1 = T²v、T = q^k 且 v < T，改写三位后含前筛在内的失败比例小于 1/(8b)。缺少该因子的输入仍需备用路径和独立时限证明。

**源码与验证。** 从 R0030 同步 BitRace/ShortTapeRace.lean、BitRace/Replay/ 下的 Compact、Grid、Log、Spill 系列及 Moment、Uneven，另更新 lakefile.toml、tools/bit-race-d3/{audit.py,check.sh} 并加入 tools/e0a/short_tree.py。云端记录为 1103 项构建、552 个模块的 14513 项声明、8 项冻结核对与 553 次内核重放通过。抽样器回归覆盖 66658 条轨迹。本轮未独立构建合并版。

**后续。** 研究对话报告同一奇模数下至多一个不同的短标记整数被低阶前筛拒绝，满足位长条件的等间距合数可让所有短字通过。相关单项编译结果待固定提交后核对，尤其要区分独立前筛与先经过结构筛的路径。
