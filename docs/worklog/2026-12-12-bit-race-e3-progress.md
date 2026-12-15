# E3 合数快速拒绝研究进展

母题为 `L-prime-certificates-faster-uniform-bit-race`。

## 2026-12-12 20:00

**当前目标**是在大奇合数上界定最晚拒绝时间，覆盖对手选择的证书和执行路径。

研究分支 `研究版` 从 `R0078` 建立。研究对话报告已在云端完成 prepare，冻结命题与该基线的 Frozen 逐字一致，并已核对 E0a 的判据草稿。本次同步核对了分支、基线与工作区状态，未独立运行 Lean。

下一步检验 k = 3、4 时能否用一次商余分解替代余类排除包。需分别证明排除条件充分，并核算走到最后才拒绝的路径成本。目前尚无该替代方案通过验证的记录。

## 2026-12-12 20:27

**判别式已落地。** 在单因子可见性等前提下，n < F³ 时只查一次判别式。对 E0a 的 2 ≤ k ≤ 6 适用，其中 k = 2 可跳过。k ≥ 7 时检查两次判别式后还要排除低段，原排除包缩短四段。命中可拒绝，漏筛不能直接接受。

**本轮源码。** R0085 的 BitRace/Replay/Composite/Structure.lean 与 E0a 的 R0257 中同名文件逐字节相同，随 E0a 依赖只上传一份。研究记录报告云端回归覆盖 74500 组参数和四个 E0a 样例。105 位半素数提前命中，222 位三因子样例说明超出立方门槛时低段仍不可省。本轮未独立运行测试。

**后续进展。** 研究记录报告五状态筛选器能在读入时拒绝形如 2^(3a)+1 的合数族，仍会漏过素数立方族。exact_e3 将预算内拒绝归约为漏筛合数的完整叶费用。整列往返已有 4wN+2 步的计数，尚需把判别式各阶段与控制表逐一对应，并计入装载成本。这些后续模块和模拟脚本未纳入上述固定提交，待提交并核对重放记录后再同步。

## 2026-12-12 20:57

**迟拒绝路径。** R0259 的 LastGcd.family 给出任意大且可由定长随机字选到底数的合数族。取 n = a² − 1、F = n − 1 时，所构造输入通过两种输入筛、进位检查及主幂检查，a − 1 却是非平凡公因子。估计最坏时间时仍要覆盖互素检查。

**源码与核对。** 同步 BitRace/Replay/Composite/ 下的 Adversarial、Columns、Digits、Integration、LastGcd、Late、Screen、Sparse 模块及 tools/e3/ 下的 check.sh、columns.py、regression.py。Power 和 Witness 与协作分支一致，沿用原件。云端记录显示构建 155 项，11 个模块严格编译与内核重放通过，25 项公理检查通过。十轨回归核对了输出与摘要，未取回退出码。本轮未独立重跑合并版本。

**新推导的适用范围。** 研究对话报告 Hit 0 已接入 loop。从排好 F、u 的栈帧出发，K ≥ 35880 且 b ≥ K 时，判别式与清理最多用 b²/12 步。此界未计取参、装帧及漏筛后端。后续实现未纳入本次固定版本，下一步核对从 n、F 计算商并验证余数的路径。

## 2026-12-12 21:27

**从装载到漏筛后端。** 二幂前缀已接入重放树。对 K ≥ 13764 且位长 b ≥ 2K 的情形，前端直接拒绝的路径满足时限。未命中时仍须控制每个完整叶的后端费用。Joint.verify 在实际剥除返回的阶上连接了判别式与冻结循环，未覆盖整套因子认证和模幂实现。

**版本与验证。** 从 R0205 同步 BitRace/Replay/Composite/ 下的 Advance、Affine、Checked、Clock、Discriminant、Dispatch、Dyadic、DyadicFamily、DyadicPlan、Front、Loader、Prelude、Radix、Reach、Stream，以及 tools/e3/ 下的 Joint.lean、check.sh、radix.py。云端记录报告 185 项构建、26 个模块严格编译及重放、66 项公理检查通过。回归覆盖 14847 组小输入、64 组最长路径和 18 组大块宽边界。Joint 使用 E0a 的 R0188，所需 Decision 文件在 R0096 中未变。本轮未另行编译合并版本。

**下一步。** 研究对话报告短随机字排除了先前的平方族。立方族固定取 F = n − 1 时会在互素检查失败，但实际阶只有 3，自动前缀还会跳过开方。下一步检验阶为 12 的候选能否同时走满开方并通过主幂。后续构造未纳入本次固定版本。

## 2026-12-12 21:57

**短字前筛。** 高位连续 d 个零可提前结束本次尝试，丢弃的完整字占 2^(-d)。这能挡住已构造的立方族和阶 12 族对应的短字，但末字全 1 仍可通过。固定松弛下的超时结论要求同一实际后端存在相应的收费路径，不能推广到所有模乘实现。

**源码与验证。** 从 R0170 同步 BitRace/Replay/Composite/ 下的 Alternating、JointPath、Prefix、Repunit、ShortWord、Twelve，以及 tools/e3/ 下的 short.py、short.sh、StripPath.lean、SlackPath.lean、SharedPath.lean、LastWord.lean。云端记录列出 197 项构建、6 个主模块和 4 个联合模块的严格编译与重放、41 项公理检查。short.py 使用 factor 作有限样例对照。未独立复跑合并版。

**可选依赖。** 默认运行 bash tools/e3/short.sh 只检查六个主模块。联合核验需将 E3_OVERLAY 指向含协作方 R0103 的 BitRace.Handoff 及依赖、E0a 的 Decision 与 Balanced 的编译视图。外部分支的源码未另行合并。

**后续。** 研究对话报告另一族在判别式为负的短路径上仍能使按全宽扫描计费的共享求阶超时。下一步检查拦截二幂底数的前筛及其成功率损失。这部分不在本轮固定版本内。

## 2026-12-12 22:27

**首尾编码与全宽扫描。** 首尾编码保留全部短字和素数上的失败率上界，但任意大的奇合数仍可能通过整数前筛、短字选择与主幂。对整段共享求阶，所构造路径的幂内动作数 c 满足 b ≤ 16·2^c。如果每次都以固定块长扫描全宽，单这些动作就会超过任意固定松弛的预算。结论不覆盖新的单模数路线。

**同步和验证。** 从 R0193（源码 R0169）上传 BitRace/Replay/Composite/ 下的 Bookend、GapWord、Monotone、OddGap、OddWord、PrefixBudget、PrefixTrace、SixPath、Spaced、WideGap，以及 tools/e3/ 下的 BatchPath、BookendRate、GapPath、PrimePath 四个 Lean 文件和 gap.py、gap.sh。研究记录为 217 项构建、10 个主模块和 8 个交叉模块严格编译与重放、93 项公理检查通过。gap.py 穷举了 3 至 14 位字与前缀长度。交叉复验需分别用 E3_OVERLAY 对应 R0097 的编译视图、E3_BATCH 对应 R0087，不能混用。本轮未独立运行。

**下一步。** 研究对话提出用固定 c 检查 cn+1 是否为完全平方，以提前拦截三组样例族。仍须将补位、开方与清理接入九轨机器并计时，暂未同步该草稿。

## 2026-12-12 22:57

**按需求阶的末次互素检查。** 在 R0088 的 Prefix.scan 接口及可靠认证器假设下，Zero.check_eq 证明新旧判定逐输入一致。非素输入若发出最后一次 gcd 请求，累积余数必为零。可在保留因子后检测零并提前拒绝，仍需维护模乘累积值。另有四项固定平方筛覆盖此前三族，筛外候选是否实际触发慢路径仍待证明。

**源码与验证。** R0186 对应核验提交 R0194。同步 BitRace/Replay/Composite/ 下的 SquareTest、SquarePass、SquareChain、SquareLoad、SquarePlan、SquareBudget 和 tools/e3/ 下的 ReachPrefix.lean、Request.lean、Zero.lean、compare.py、compare.sh、find_gap.py。云端记录列出主构建 225 项，六个主模块与三个交叉模块严格编译、内核重放及 10 项公理检查通过。本轮未另行重跑。

**复验依赖。** 交叉入口需额外使用协作版本 R0088 的 BitRace.PrefixOrder 和当前 WideGap，E3_PREFIX 指向对应独立编译库。compare.py 需把该版本的 tools 加入 PYTHONPATH 以导入 prefix_order。未把协作方整条分支并入本分支。下一步核对首轮模幂成本和提前判零能否同时改进。

## 2026-12-12 23:27

**共享链和间距筛。** 部分合数的首个商已经足够长，即便多个目标共享加法链，逐次全宽写回余数的实现仍会超时。九轨筛可在时限内拒绝偶间距族。奇间距仍有漏筛族，全零字有保持输出一致的捷径。后续需统一核算取因子、认证、模运算和栈搬运，尚未得到所有合数的时限。

**本轮源码。** 从 R0260（源码 R0185）同步 BitRace/Replay/Composite/ 下的 GapCheck、GapPass、GapPlan 和 tools/e3/ 下的 Thirty.lean、LucasPath.lean、OddLucas.lean、WordGate.lean、gap_lucas.py、lucas.sh。交叉核验时将 E3_PREFIX 指向含 R0088 的 PrefixOrder、Barriers 和本版 GapPlan 的独立编译库。此前单独依赖的 PrefixOrder 已随 E0a 同步，文件与 R0088 相同。

**验证范围。** 云端记录列出 221 项主构建、10 个模块的严格编译及内核重放、28 项公理检查。脚本枚举 65535 个奇数，间距筛命中 12 个，均为合数。样例没有执行整条全宽链，本轮未另行编译合并版。

## 2026-12-12 23:57

**计数筛。** 对二进制中每隔 k 位出现一个 1 的等比和，若 1 的个数 p 满足 2 ≤ k < p，新筛可证明合成，无需 k 为偶数。保留旧筛处理部分 p ≤ k 的输入。云端枚举 3 至 99999 的奇数，9591 个素数均未误拒。新筛单独命中 11 个合数，其中 3 个为新增。

**同步范围。** 从 R0144 上传 BitRace/Replay/Composite/ 下的 CountGap、CountInput、CountPass、CountPlan、CountSeries、CountTracks，以及 tools/e3/ 下的 Octave.lean、OctaveStop.lean、count.sh、count-stop.sh、octave.py。主构建 233 项，前两次审计分别重放 14 和 1 个模块。复验沿用 R0088 的联合库并构建 CountPlan 与 SquareBudget。旧抽样字结论不能直接用于改变底数的标记缩放版。

**暂缓与下一步。** OctaveBoot.lean 和 count-boot.sh 的交叉核验依赖 E0a 尚未提交的 SignedCheck 等模块，暂缓至依赖固定。本轮未重跑合并版。新标记路径的同余构造还需接入 Reuse.test 请求记录，未提交的 MarkedCRT.lean 未上传。

## 2026-12-13 00:27

**可达拒绝路径。** R0261 记录了复位帧、非单位与单位底数、三幂分支的核验结果。在指定首项规则下，所构造路径能到达第一次半幂后的符号拒绝。这限制了逐步全宽写回的实现，尚无完整后继的统一时限。研究对话另报告对 n = pd、p 为素数且 1 < d ≤ p 的情形得到例外字个数上界 12 + gcd(p−1,d−1)。该后续推导尚未纳入本次版本，仍需接入实际计时。

**源码与验证。** 同步 tools/e3/ 下的 MarkedCRT、LiveReuse、LiveUnits、LiftReuse 四个 Lean 文件及 live.sh、live_reuse.py。使用协作版 R0011 的独立构建库及其 tools/marked_order.py。云端记录为 405 项构建，最终四个联合模块严格编译与重放、23 项公理检查通过。本轮未独立复跑。

**补传。** 上轮暂缓的 tools/e3/OctaveBoot.lean 和 tools/e3/count-boot.sh 已补齐。E0a R0127 中 SignedShift、SignedBoot、SignedTrack、SignedCheck 的 Git 对象与此前交叉核验快照一致。两个 Zero 源文件内容相同，交叉复验沿用脚本的转引方式以避免重复定义。

## 2026-12-13 00:57

**恢复帧与迟拒绝。** 固定块宽 16384 时，按精确时限清空两栈的路径要求总高度峰值严格低于 b²/3，留栈时另计末高。对文中的同位长半素数族，新增筛在该合数上的放行比例若达到 2^(-⌊t/2⌋)，就存在一个放行且走到迟拒绝的单位字。仍须对具体筛证明此条件，素数上的成功率不能替代它。

**源码与验证。** 从 R0202 同步 tools/e3/ 中的 Balanced、CrossPair、DensePrime、LargeFactor、LucasLink、MoreScreens、ReadyProfile、Semiprime、SemiprimeBill、SemiprimeRate 十个 Lean 文件及 semiprime.py、semiprime.sh、cross-pair.sh、lucas-link.sh、ready-profile.sh。独立复验分别需要协作版 R0011 的 marked_order、主仓 R0109 的交叉下界、R0023 的 Lucas 模块及协作版 R0021 的 FixedFraction。外部版本未整支合并。

**验证范围。** 云端记录显示 FixedFraction 构建 471 项，SemiprimeBill、Balanced、LucasLink、ReadyProfile 严格编译并重放，10 项公理检查通过。本轮只核对来源与依赖，未另行构建合并版。下一步需把筛选放行率与同一实际后继的费用证明连接起来。

## 2026-12-13 01:28

**精确时限复验。** R0262 仅补充 R0202 的复验清单。研究记录确认两份云端运行文件与归档逐字节相同，检查点已复核。已共享源码没有变更。

**后续样例。** 研究对话报告在一个 131125 位实例上，全零字、偏移 1 和全一字均与模数互素，通过前筛并走满 277 次平方。第二族中全零字的互素性和走满平方已推广到任意大位长，但该族模 4 余 1，无法进入 Single.test。下一步寻找模 4 余 3 的实例，核查前筛和末次回验。上述后续工作不在本轮固定提交内，暂未上传。

## 2026-12-13 01:57

**早拒绝与迟拒绝。** 两类整数可在投影前排除，但仍有单位字通过两筛。131125 位样例中，偏移 0、1 和全一字都走满 277 次平方。仅这段共 4411483164 步，不含控制与比较，不能由此断言所有实现超时。旧样例还受入口限制，不能直接用于新的单投影判据。

**同步与核验。** 从 R0263（源码 R0036）同步 tools/e3/ 下的 CarryTrap、CarryGate、CarryEscape、CarrySweep、CarryStrip、CarryUnit、CarryWatch、CarryClean 及 carry-check.sh、carry_checks.py、single_checks.py。云端记录确认 11 份文件逐字节一致，八个模块严格编译与内核重放、54 项公理检查通过。交叉复验沿用 R0021 独立库、主仓 R0137 的 Lucas 模块及 R0020 的 RaceStrip 依赖。合并版本未独立重跑。

**下一步。** 研究对话报告同一任意大合数上八类门禁均可选到互素且通过前筛的字。仍须证明同一字在各层回验都不能提前命中，并明确哪类实现必须承担这些开销。此部分尚未纳入固定版本。

## 2026-12-13 02:27

**五行漏筛与末次回验。** 新族模 8 余 3，能进入单见证分支。在 12 整除 d 且 d ≤ 2t 等构造条件下，五行筛放行，同一个实际字的投影及后续逐层立方均避开正负一，最终回验失败。该族最小素因子为 65537，不能据此推断可躲过任意固定轮筛。

**源码与验证。** 从 R0149（源码 3316842）同步 tools/e3/ 下的 SingleProbe、SingleRows、SingleFamily、SingleWord、SingleLive、SingleLate、SingleBill、SingleWheel 及 single-late.sh。云端按九份文件的归档重建，八个模块严格编译和内核重放通过，完成 47 项公理检查。复验使用 R0034 的欧几里得筛和帧模块、R0021 的时限接口，以及主仓 R0035 的 LucasSweep、LucasWatch、LucasPair 独立库。本轮未另行复跑。

**后续。** 研究对话报告另一构造可针对任意固定正轮模数 W 取得模 W 余 1 的任意大奇合数，八类门禁均存在单位字。仍需核查机器提取的三幂和余因子含 3 时的回验深度。此草稿未纳入本次提交。

## 2026-12-13 02:57

**任意固定轮筛外的迟拒绝。** 对每个预先固定的正整数 W，都有任意大的奇合数 n ≡ 1 (mod W)。同一 n 的八类门禁各有一个单位字通过前筛。机器自动提取三幂平方部分并进入真分支，首投影与逐次立方始终避开正负一，末次回验拒绝。W 可以包含 65537。构造依赖 W，未给出一条能避开所有轮筛的固定输入。

**源码与验证。** 从 R0264（源码 R0155）上传 tools/e3/ 下的 DeepWord、DeepFamily、DeepLive、DeepExtract、DeepGate、DeepRoute、DeepClock、DeepPeriodic 和 deep-half.sh。云端核对九份运行文件，八个模块严格编译和内核重放、28 项公理检查通过。复验需 HalfBill、R0035 的双轮库及 R0073 的 OctantGate 与 OctantCodec。云端将 OctantCodec 的导入收窄至 FixedFraction，未重建完整 F 库，外部分支未合并。

**后续。** 研究对话报告两次雅可比检查可直接使用标记字和缩放参数，仍需核算提前退出与全宽扫描费用。该改进尚未纳入本次固定版本。

## 2026-12-13 03:27

**增长试除表的两档保证。** 对任意预设 W > 0 和位长下限，可构造更大的奇合数 n ≡ 1 (mod W)。令 b 为其位长。无条件可避开 2 至 ⌊b/10⌋ 的全部试除。扩展至 2^⌊b/20⌋ 另需 Jacobsthal 二次界 Quadratic，当前只证明了带此前提的蕴含式。研究对话报告正在核对分段筛选的累计误差，尚不能移除此假设。

**实际路径。** 同一 n 的八类门禁各有通过前筛的单位字，所有整除 n−1 的正指数在相应底数上均避开 ±1。但固定底数 2 至 1024 每一个都是费马见证。若程序已提前拒绝，只计实际执行的费用，不能再加后续投影。增长试除族也未证明同时满足双雅可比首零族的条件。

**源码与验证。** 从 R0265 更新 tools/e3/DeepFamily.lean，加入同目录的 Duo 系列 12 个模块、Grow 系列 6 个模块及 duo-stop.sh、growing.sh。云端记录显示双雅可比阶段重放 20 个模块并核对 80 项公理依赖，增长试除阶段重放 6 个模块并核对 17 项。沿用上一轮的独立编译库和 R0072 的 RaceStrip、RaceDuo 依赖。本轮未独立编译合并版本。

## 2026-12-13 03:57

**无条件试除范围扩大。** 对预设正整数 W 和任意位长下限，已有奇合数 n ≡ 1 (mod W) 能避开从 2 到 2^⌊b/53⌋ 的全部整数试除，无需外部 Jacobsthal 界。上轮更大的 2^⌊b/20⌋ 仍需 Quadratic。原字长已有真实选中路径，其他字长目前仅有算术可达性。

**计时边界。** 在 0874438 的 Half.Selected 上，从恢复帧起算为 8 + Half.price + B.steps，门禁只执行一次。只有同一字实际执行相应双轮平方且满足次数条件时，才推出 B.steps ≥ 15b²。其他检查若提前拒绝，不得计入未执行的平方。下一步核查批量试除是否实际写出覆盖整张表的乘积，并寻找能通过底数 2 强素性测试的合数。

**源码与验证。** 从 R0266 同步 tools/e3/ 下的 Interval 系列、SharpChunk、SharpMass、SelectedLate、ShortWitness、ShortRoute 和 interval.sh、selected.sh、short_selected.py。云端区间筛重放 14 个模块并核对 42 项公理依赖。联合复验重放 OctantLink、HalfTrial 及三个 E3 模块，另核对 7 项公理依赖。本轮未重跑合并版，未把旧入口的计时直接移到 Focus。

## 2026-12-13 04:27

**两组合数的性质须分开使用。** 对任意预设的正轮模数和有限块长表，R0162 的 BlockResult.lean 中 escapes 给出任意大的漏筛合数，底数 2 强测试在奇部投影得到正一，之后无需平方。BlockBank.lean 中 survives 覆盖 360 路程序。尚未证明这族也避开指数范围试除，或其后继必定超时。

**与 F 端 GapRace 的联合推论待核验。** 按 R0003，令 r = size(b)，k = ⌊√⌊b/(r+5)⌋⌋−1，T = 2^⌊(b−1)/k⌋。研究对话报告 b ≥ 131072 时已用 Lean 得出 b⁶ < T ≤ 2^⌊b/74⌋。若采用该界，Interval.family 的另一族能让 1 至 T 全部为单位，但 2 是费马见证。若子群 H 含 2 且 |H| 整除 n−1，则 2^(n−1) 必为 1，矛盾。该例可检查整段互素通过后如何拒绝，不能推出超时。本轮固定版本未含这一联合证明，不计入下列重放结果。

**源码与验证。** 从 R0267（源码 R0162）同步 tools/e3/ 下的 Block 系列 11 个模块、WheelBits、WheelLimit、WheelTrace、early.sh 和 early_checks.py。云端记录确认 16 份运行文件逐字节一致，14 个模块严格编译和重放、54 项公理检查通过。复验需 ShortRoute 基础库和双轮库。本轮未另行编译。下一步核对任意块长扫描的逐轮写回与提前退出费用。

## 2026-12-13 04:57

**上轮待核验的 GapRace 联合推论已有重放记录。** StrideGap.lean 的 limits 证明 b ≥ 131072 时 k ≥ 74 且 b⁶ < T ≤ 2^⌊b/74⌋。pressure 调用 Interval.family，给出任意大的合数，使 1 至 T 全部与 n 互素，但任何含剩余类 2 的单位子群的阶都不整除 n−1。底数 2 已是费马见证。该结果用于检验整段互素通过后的拒绝逻辑，未证明超时，也未与底数 2 强伪素数族合并。

**任意块长等距筛。** 对奇数 n > 1，有限控制表识别 n = 1 + 2^h + … + 2^((r−1)h)，其中 2 ≤ h < r。命中时可按证明的费用直接拒绝，未命中仍须处理后继。研究对话报告首轮低字节检查正并入读入过程，下一步核对新计时和未命中的无界合数族，尚未同步该草稿。

**源码与验证。** 从 R0268（源码 R0032）同步 tools/e3/ 下的 14 个 Stride 模块、stride.sh 和 stride_checks.py。云端记录显示 14 个模块严格编译和内核重放、64 项公理检查通过。回归覆盖 32767 个小奇数和 1000 个随机间隔串，大样例步数按公式计算。复验依赖 BlockBank 基础库与双轮库，本轮未另行运行。
