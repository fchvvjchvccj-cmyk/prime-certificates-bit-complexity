# 素数证书严格竞速 · 交接说明

2026 年 12 月 13 日（UTC+8）　[原题](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) · [冻结命题](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace.lean) · 最后代码 8604246 · [研究记录](worklog/2026-12-13-bit-race-f-progress.md)

**当前状态**　A 至 D 已合入。最后一个局部核验器已在冻结双栈语义下完成。**尚无无条件的 `D3.Frozen` 证明，E、F 严格时间界仍未闭合。** 本轮到此收尾，停止定期检查和推送，未向题站提交母题。

## 给接手者的一段话

> 请从 `研究版` 的 `8604246` 或其后续交接文档提交接手。先读 [BatchRace](BatchRace.md) 和 [CoinRace](CoinRace.md)。固定槽数的乘法、内部重排、同步约化和真假判断已经一起计价。请优先检查 `Frame.ready` 到 `Parallel.rows` 的实际程序，列出系数从哪里来、哪些数据必须保留，以及不合格输入何时退出。不要把候选的存在性当成限时构造，也不要把一次局部通过当成素性。保持冻结题面和现有协作分支，新的代码在独立分支验证。

## 版本与边界

| 项目 | 接手基线 |
| --- | --- |
| 共同基线 | ABCD · R0221 和 EF 拆题 · R0220 |
| 本次交付 | 研究版 的 `8604246` 是最后代码，R0180 附数表与进度。此后只补交接材料。 |
| 对照分支 | `main` 固定在 R0010，`研究版` 固定在 R0012。这是本轮核对的快照，不限制协作者之后更新。 |
| 冻结环境 | [Lean 4.36.0](../lean-toolchain)，[Mathlib R0225](../lake-manifest.json)。`BitRace/Model.lean`、冻结入口、依赖锁和工具链与上述 ABCD 及汇总版逐文件一致。 |
| 分工 | 此前我方负责替代判据、E2 和 F，协作者负责 Lucas、通用模幂和 E3。本轮临时兼看双方资源，未合并或改写协作者的分支。恢复研究时再协调分工。 |

## 已证明的部分

| 要找的内容 | 入口与适用范围 |
| --- | --- |
| 首次停机、CM 路径、Miller 下界、固定机正确性 | [ABCD](../BitRace/ABCD.lean) 和 [审计脚本](../tools/bit-race-d3/audit.py)。固定机正确性及多项式时间本身不足以推出竞速。 |
| 一位生成、失败重试、核验尾串 | [Coin.solve 和 Coin.close](../BitRace/CoinRace.lean) 及 [费用说明](CoinRace.md)。先做[三项筛](TernaryRace.md)，再取一位得到原始标记 19 或 27，使用[同帧筛](GuardedRace.md)和低阶筛。成功质量和失败费用都在前缀树上计算。 |
| 局部数学判据 | [次数提前终止](DegreeRace.md)、[独立缩放](ProjectiveRace.md)。给定有合法次数和单位首项的因子，全部卷积槽同余可推出 `Restricts n h`。素数上有短系数存在性证明。 |
| 最后一个已连通的程序 | [BatchRace](BatchRace.md) 和 [Lean 入口](../BitRace/BatchRace.lean)。`Parallel.projective` 给出预排工作区上的真实 `Runs`，`Parallel.accepted` 连接到上述轨道限制。`Parallel.finiteState` 要求固定 $h,K$ 及有限后继。 |
| 其他可复用程序 | [带符号打包](PackedRace.md)、[三轨回绕](CyclicRace.md)、[保留乘积](AccumulateRace.md)、[单块商](LocalSlotRace.md)、[多块商](WideSlotRace.md)。调用前核对数据排列、进位界和返回时保留的轨道。 |

**样例账本**　取 $b=131072,K=16384$。无重扫的一位前端费用 $H=157274050$，可用的素数后端帽为 $\lfloor16b^2/25\rfloor=10995116277$，$2H+\mathrm{cap}=11309664377<V(b)=11453802336$。这给出严格时限的充分条件。19 槽、周期 1、12 列时，单次局部组件用 **638,597,624** 步，含一次内部重排。从原始输入装出工作区、其余模数和最终排除还须另计。131073 位、间距 65536 的三项输入对任意证书恰在 4,456,466 步拒绝。该样例不能用作所有合数的最坏界。

## 剩余工作和接线顺序

1. **给出一台统一机器。** 从 [`Focus.Engine.run`](../BitRace/Replay/FocusEngine.lean) 实际持有的 `Frame.ready`、空输入和空 B 栈开始。保留 [`Brief.keep`](../BitRace/Replay/BriefPrice.lean) 的原始字、非零蒙哥马利缩放和复位帧。为 `Parallel.rows` 构造两组按位块排列的系数、零累加器、一份模数和两个标志，证明时间与栈底。若每次更换 $h$ 都要重选控制表，就还缺适用于所有输入的统一性证明。
2. **补齐 E0a。** 找到且限时生成所需的因子、缩放和证据。恶意数据要检查系数范围、首项单位、次数和及最大公约数条件。对不同辅助模数用 [Degree.Found](../BitRace/DegreeRace.lean) 的网络和终检排除所有候选因子。只验一次同余不足以做全局判断。
3. **同时核算 E2、E3、F。** 选择 $K\ge16384,M\ge8K$，给出同一对 [`Scout`](../BitRace/Replay/Scout.lean) 和 `Engine`。`Degree.solve` 需要所有活跃字上的 `T.yes ↔ Found`、每个大素数所有活跃字的 `Brief.Cap` 和 `Coin.Fallback`。若走 `Coin.close`，另给 `T.Safe` 与 `Brief.All`。不能只证明存在一个成功字就忽略另一条活跃分支。
4. **逐条覆盖漏筛。** `Coin.Fallback` 要求大奇合数同时逃过三项、同帧、低阶三筛后，每个允许的重扫数 $j$ 和活跃字 $z$ 都有 $H(K,b,j)+T.\mathrm{steps}(n,z)<V(b)$。先把组装、计算、退出、输出和停机列入同一账本，再做严格不等式。重试由 `Coin.paid` 处理。
5. **最后复验。** 只有为上述前提构造真实对象并在原声明上取得不带额外假设的 `D3.Frozen`，才进入母题提交准备。

**交接后的第一个可验收结果**　以 $h=19$ 的固定实验为起点，给出 `Frame.ready → rows → View → 后继` 的实际读写顺序和逐段 `Runs` 时钟。若系数来源仍依赖一台未实现的分解器，先把其输入输出、失败条件和可支配费用列明。把 `Parallel.run` 的时钟加一次即可，毋须再次为内部重排或 19 次比较收费。

## 不能删掉的反例和参考材料

- [次数与单位群](DegreeRace.md)　$15$ 模 $8$ 的单位群不循环。$51$ 模 $13$ 有真实分解但次数条件失败。$103$ 模 $13$ 可以合用四次和六次证据，重复四次证据无效。
- [非单位](ProjectiveRace.md)　模 $9$ 的两个非零首项都取 $3$ 时乘积可能为零。负差值及 $|x-y|=B^L n$ 的边界见[余数比较](WideSlotRace.md)。[三项筛](TernaryRace.md)保留 $73$ 这一素数放行样例，以及不等间距不能误拒的样例。
- [轨道下界](OrbitBound.md)　现有网络和终检假设下，纯二次特征在至少 131072 位时仍留下超过 $2^{32748}$ 项。只排除了相应的逐项遍历方案。[位移表](ShiftRace.md)和[半宽系数](HalfRace.md)保留备选的数学接口。
- [协作者四组代码核对](PeerAudit.md)记录已复用的七个模块与其他实现的布局前提。[外部算术核对](ExternalArithmetic.md)固定 OpenAI 数学仓库 `R0222`。第 379 系列中，独立验证了同步卷积和精度进位两个源模块、七条指定定理。没有将完整多带乘法、傅里叶电路、第 142 系列分解或 12 月 12 日其他成果作为本题的时间证明或新增公理。

## 如何复验

在仓库根目录使用锁定的 Lean、Mathlib 和启用断言的 Python 3（本轮为 3.13.14）。源码包不含依赖和构建缓存。在依赖已就绪的 Bash 环境执行

```sh
lake build
bash tools/bit-race-d3/check.sh
python3 -m tools.batch_race
python3 -m unittest tools/test_*.py
```

只看最后部分可用 `lake build BitRace.BatchRace` 和 `python3 -m unittest tools.test_batch_race`。逐模块重放全项目可用 `bash tools/bit-race-d3/check.sh --replay`，耗时较长。若只需复核最后增量，可用下面的命令重放新增的 11 个模块。生成的独立 `Audit` 由检查脚本保存在其输出目录中。

```sh
for src in BitRace/Replay/Bulk*.lean BitRace/BatchRace.lean; do
  mod=$(echo "$src" | sed 's/\.lean$//' | tr / .)
  lake env leanchecker -v "$mod" || exit 1
done
```

**本轮实测范围**　Windows 上用锁定工具链和本机同版本依赖映射做整库增量构建，19,633 项通过。独立审计关闭自动隐式参数并把警告视为错误，覆盖 653 个模块、16,925 个声明和 405 条核对定理。依赖仅有 `propext`、`Classical.choice`、`Quot.sound`。匹配 `tools/test_*.py` 的 57 个文件共 319 项测试通过。本轮单独用 `leanchecker` 重放 11 个新增模块和生成的 `Audit`，未将这一范围扩大表述为全库逐模块重放。

`Frozen` 命题正文的 SHA-256 为 `01f9a26256f47eaf7baeaef7304c4e01922138144592c61bee430e7f4802fc37`。复验脚本自动核对此值。请勿使用 `sorry`、附加公理或绕过内核的计算替代证明。
