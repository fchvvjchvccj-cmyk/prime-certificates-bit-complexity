# E3 · 任意固定轮筛外的自动取因子迟拒路径

## 结论

命名空间为 `BitRace.Replay.Composite.DeepHalf`。对任意预先固定的正整数 W、起算参数 M ≥ 131072 和位数下界，存在同一个更大的奇合数 n，满足 n ≡ 1 mod W。八个门禁类各有一条真实标记字 z，使得下列条件同时成立。

- 标记整数 X 和缩放后底数 a 均与 n 互素，Dispatch.reached 通过。
- 对每个 e | n−1，都有 a^e ≠ ±1 mod n。
- 对 q = 3，Half 后继从恢复帧自动取得 T = 3^⌊ν₃(n−1)/2⌋，V = (n−1)/T²，且 V < T。实际比较选择真分支。
- x = a^(VT) ≠ 1，沿 x 的逐次立方直到 x^T 都不为正负一。SquarePart.probe 最终给出 false。

取 W 为任何有限试除表的乘积即可。W 可包含 65537。上一轮的固定因子族会被这一项拦下，本轮不受这项限制。证明没有提供一条同时躲过所有 W 的固定合数，也没有证明可计算的紧凑位数样例。131347 位实验与本轮存在性证明分开。

## 构造和同字证明

1. [DeepFamily.construct](../tools/e3/DeepFamily.lean) 和 [DeepLive.family](../tools/e3/DeepLive.lean) 取 m = W·1024!。利用 Mathlib 的素数等差数列定理选择 p > 1024^(12m)，p ≡ 2 mod 3。用中国剩余定理取正数 v ≡ m mod m(p−1)，v ≡ −1 mod p。令 t 为足够大的 φ(p)φ(p−1) 的倍数，取 n = v·3^(2t)+1。则 p 是真因子，n−1 ≡ m mod (p−1)，m | n−1，v < 3^t。p、v、t 只用于证明。
2. [DeepWord.pair](../tools/e3/DeepWord.lean) 令 w = 1+⌊3b/8⌋，U = 2^(w+3)，Y 为不超过 U/256 的最大三幂。于是 256 ≤ ⌊U/Y⌋ < 768。对 i < 8 选 c ≡ (8i+3)Y^31 mod 64，取在 ⌊U/Y⌋ 之后的下一个完整 64 元区间中。两个标记整数 cY 和 (c+64)Y 都落在 [U,2U)，模 64 余 8i+3，且 c+64 ≤ 1024。两者都可编码为真实 w 位字。
3. 设 R 为前端使用的蒙哥马利基数。如果低阶筛拒绝单位字，则 a^12 = 1。如果对某个 e | n−1 命中正负一，则 a^(2(n−1)) = 1。两种情况在模 p 下都推出 a^(12m) = 1。若同类两字都满足该等式，利用 X ≡ Ra 以及 Y 的可逆性，消去共同因子得到 c^(12m) ≡ (c+64)^(12m) mod p。这两个正整数严格递增且小于 p，矛盾。无需控制 R mod p。对应 Trap.reduce、Trap.choose、Trap.live。
4. [DeepExtract.Trap.fit](../tools/e3/DeepExtract.lean) 显式处理 v 中多余的 3。真实重数 k = 2t+ν₃(v)，T ≥ 3^t，V ≤ v。故 V < T。stages 直接对接真实指数。prior 另证上一轮 n = 4358144962·3^(8t)+1 的自动提取结果是 k = 8t、T = 3^(4t)、V = 4358144962。

## 门禁与真实指令

[DeepGate](../tools/e3/DeepGate.lean) 全程用 Octant.codec。目标 f 可由 n 的最低 K 位块任意选出。selected 取同一 n 对应的目标类，pick 证明原始三位与编码后标记 (X mod 64)/8 同值。只执行一次 Octant 门禁。通过前筛的选中字读四位并写回四位，随后 Wheel.attach 做一次完整往返，最后 Backend.job 做取因子、比较与分流。enters 确定后端接到的实际五轨帧、空整数带和空 B 栈。run 给出原始 Frame.ready 上的完整 Runs 等式，前提是给出真实 Backend 及其 Tests 证明。

记 K = 16384，N = limbs b K，j₀ = ⌊log₉(2^K−1)⌋，D = (20K+8)N+4。选中且漏筛的同一路径逐段收费如下。

| 阶段 | 步数 |
| --- | --- |
| 共同前端 | Dispatch.fixed K b |
| Octant 读出并恢复 | 8 |
| 固定轮筛 W | D，至多 26b |
| 三幂提取与比较 | (⌊k/(2j₀)⌋+3)D，与门禁 8 步合计至多 b²/512 |
| 后端 | B.steps n z |
| 末尾 | 1 |

非素数时限右边为 CM.V b + c + WordScan.width b，c 为固定余量。前筛已拒绝的字没有后续分流。此处没有叠加 Eighth 门禁，也未把轮筛放入原复位扫描。

[DeepRoute](../tools/e3/DeepRoute.lean) 用 Route.square 记录每次真实 LucasPair.Wired 接线，保留平方完成后检查结果所指向的后继。Route.link 允许两次平方之间任意真实换帧、乘法和比较。Route.done 可立即退出。path_time 从同一 Runs 的唯一性导出

    B.steps n z + 1 = tree.time [] + j·⌈N/2⌉·((12K+8)N+4)

tree 保留未列入 j 次平方的工作及停机。不能直接把 j 替换成预排带长或抽象加法链长度。

[DeepClock](../tools/e3/DeepClock.lean) 的 prices 分别给出首投影 VT < 2^(j+1) 时后端至少 23b²，末回验 T < 2^(j+1) 时至少 15b²。任一项均足以超时。obstruction 在单条路径否定 Remaining。unbounded 若所述选中漏筛字均有足够长的真实 HalfPath，就对任意固定余量与起算位数否定 Deadline。这个排除条件不要求把两段相加。Tests 只给逐字布尔等价，不能推出实际经历了多少次平方。尚无满足全域预算的具体模幂后端。

## 哪些改进仍可能有用

[DeepPeriodic.periodic](../tools/e3/DeepPeriodic.lean) 对额外筛 pass(n mod W, i) 给出独立的算术限制。若每个充分大的素数至少留一个 Octant 选中字，取一个大素数 q ≡ 1 mod W·2^K，再用同一模数要求合数族。两者的余数和目标类相同，所以额外筛必有漏过的迟拒字。该结论只用素数侧非空，不将素数成功比例搬到合数侧。没有把额外筛的代码或收费计入上述表格。

给 E0a 的建议是优先尝试依赖更多实际字位或动态算术信息的廉价判据。上述证明不排除双雅可比筛、随 b 增长的模数或缩短指数。给 E0c 的接口是 HalfPath 和 path_time。若后端换用融合平方、非全宽表示或不同的退出条件，需要分别证明真实接线与剩余费用。当前结论只涉及受限实现，尚未完成 E3 整机。

## 来源和复验

- 本地 E3 基线 R0149，云端独立目录 `${WORKDIR}`。view12 继承上轮 view11，LucasPair 仍用 R0035。
- E0a 提交 R0072 的 44 个依赖文件均已与云端实际编译的源码逐一比对，内容完全一致。运行副本保存在独立数据盘 e3-half.tar，SHA-256 为 `原校验值已省略`。HalfJob 和 HalfBill 的 Git 对象分别为 R0150、R0151。
- F 端 [OctantGate](../BitRace/Replay/OctantGate.lean) 与 OctantCodec 经 gh api 比较 R0152...R0073 取得。原始文件的 Git 对象与上游相同，分别为 R0153、R0154。独立验证仅将 OctantCodec 的导入从 BitRace.CutRace 收窄为 BitRace.FixedFraction，定义和证明不变。没有重建 F 端全库。
- 以上 46 个依赖文件在 view12 严格编译及内核重放。使用已准备的依赖库复验本轮源码如下。

```bash
cd ${WORKDIR}
export TMPDIR=$PWD/tmp XDG_STATE_HOME=$PWD/state XDG_CACHE_HOME=$PWD/cache
p=${WORKDIR}/rootfs/opt; export PATH=$p/lean/bin:$PATH LEAN_PATH=$p/mathlib/lib LEAN_NUM_THREADS=4;
E3_LOG_DIR=logs/phase12 bash tools/e3/deep-half.sh view12/.lake/build/lib/lean pair11/lib
```

2026-12-13，E3 本地提交 `R0155` 的九份运行文件与云端编译副本逐字节一致。e3-final12.tar 的 SHA-256 为 `原校验值已省略`。Lean 4.36.0 全部八模块通过三项严格编译选项与 leanchecker -v 内核重放。28 项公理检查只允许 propext、Quot.sound、Classical.choice。日志在 `logs/phase12/half.EDCQI5AR`，云端检查点 `checkpoints/phase12/verified` 的 SHA-256 为 `原校验值已省略`。

```bash
sha256sum --quiet -c checkpoints/phase12/verified
sha256sum --quiet -c logs/phase12/half.EDCQI5AR/SHA256SUMS
```
