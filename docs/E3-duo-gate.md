# E3 · 两个模数共用一次双栈扫描

2026-12-13。接续[上轮的动态因子筛](E3-factor.md)，本地基线 `R0156`，分支 研究版。命名空间 `BitRace.Replay.Composite.DuoGate`。核心程序用确定性双栈指令，费用由 Runs 和 Step 证明。位长试除、普通奇数的三项筛与下游 Coin.backend 保持原有接口。

## 1. 哪些候选可以省掉

令 n=2^b−1，s=size(b)。合数位长由原位长试除器拒绝。以下针对素数 b≥8。

素因子 p 满足 ordₚ(2)=b，故 p=2ib+1。b 是奇数，2^((b+1)/2) 在模 p 下的平方等于 2。由二的平方剩余判据，p 模 8 余 1 或 7。于是 ib 模 4 余 0 或 3。设 g=b mod 4，每四个连续指标只有两项需要检查。见 [DuoShape.mod_eight 与 eligible](../tools/e3/DuoShape.lean)。

| b mod 4 | 第 k 轮第一项 i | 第二项 i |
|---|---|---|
|1|4k−1|4k|
|3|4k−3|4k|

每轮都检查 2ib+1 是否整除 n，不要求候选本身为素数。k 从 1 递增到 s+3。第一条轨道和第二条轨道同时更新，任意一条命中就退出。机器在 b<8 时关闭这条拒绝条件。对 b≥8 的素数，b 实际至少为 11，故两条轨道上的候选都严格小于 n。

[DuoFloor.exact_screen](../tools/e3/DuoFloor.lean) 证明，新前端拒绝 n 当且仅当存在小于以下数值的素因子。

```text
F(b) = 2(4(s+4)−g)b + 1
```

`locate` 给出 p 所在轮次，`prime_floor` 和 `coprime_below` 描述未命中时的最小素因子及互素范围。上轮界为 F₀(b)=2(s+2)b+1。`improves` 证明 F(b)−1>4(F₀(b)−1)，`preserves` 证明 b≥8 时旧前端命中的全一串全部保留。没有假设两个模数独立。

## 2. 双轨程序怎样共享工作区

物理工作区有 W=2s+3 列，每列六个数据位加一个栈标志。六位记录 b、轮内计数 d、h=kb、两条余数及轮次进度。上轮每列五个数据位，只有一条余数。列内用有限进位同时生成两个半模数 H₁=4h−gb、H₂=4h，免去单独保存第二个半模数。

- [DuoCells](../tools/e3/DuoCells.lean) 的 `digit_eq` 验证有偏进位，`joined` 给出两条逻辑轨道合回物理列的恒等式。
- [DuoSpin](../tools/e3/DuoSpin.lean) 的 `simulate`、`trip` 把两次单模数递推归入同一次实际往返，更新 rₗ=(2^d−1) mod (2Hₗ+1)。比较、计数和零值检测在同次往返内完成。
- [DuoReset](../tools/e3/DuoReset.lean) 换模时读取 b 的次低位，设置下一轮的 h 并消耗一个进度标记。[DuoCount](../tools/e3/DuoCount.lean) 和 [DuoLoad](../tools/e3/DuoLoad.lean) 从三列高位空列开始计数。每次有效二进制长度增长，同时补一列空位。
- [DuoEngine](../tools/e3/DuoEngine.lean)、[DuoRound](../tools/e3/DuoRound.lean)、[DuoRun](../tools/e3/DuoRun.lean) 证明真实循环、第一次命中和终止。只有末轮向另一栈写回 b 个真位。如果末轮才命中，仍已支付这笔写回费。

这样共享了输入、进度、半模数来源以及每趟物理扫描。所有结论只使用实际指令的运行语义，没有把几何权重换算成双栈步数。

## 3. 费用、适用范围与代价

设 j 是实际执行的轮数。通过位长试除后增加的费用为

```text
A(b,j) = 33b + 14s − 16 popcount(b) + 23
       + j (b+1)(28W+4) + [j=s+3] b + 7W + 2
```

其中 28W+4 是一次七位列往返，b+1 包括一次换模和 b 次双余数更新。[DuoCompare.full_budget](../tools/e3/DuoCompare.lean) 对所有 b≥131072 证明 5A(b,s+3)≤7A₀(b,s+1)，A₀ 为上轮的单轨筛费用。这个 1.4 倍上界比较的是相同 b 下两张表各自完整扫描的费用。早退的轮次可能不同。新表单轮更贵，不能据此推断所有输入都会加速。

[DuoTest](../tools/e3/DuoTest.lean)、[DuoRoute](../tools/e3/DuoRoute.lean)、[DuoBound](../tools/e3/DuoBound.lean) 与 [DuoFrozen](../tools/e3/DuoFrozen.lean) 证明合数位长不付这笔附加费，非全一奇数沿用原三项入口费用。前置 t 包括奇数读入、位长试除以及实际触发的扫描。前端命中花 t+3，b≥131072 时 4(t+3)≤b² 且 t+3<V(b)。`compiled` 仍以地址等价和入口编号为条件证明最小燃料，没有展开大规模有限控制表。

[DuoBudget](../tools/e3/DuoBudget.lean)、[DuoLedger](../tools/e3/DuoLedger.lean)、[DuoClose](../tools/e3/DuoClose.lean) 和 [DuoReduced](../tools/e3/DuoReduced.lean) 沿用 E=F=max(M,16777216)，机内的 M 不变。b≥16777216 的全一分支仍有 300(t+3)≤b²。放行后空证书总费 t+3。观察器放行且标记活跃时，每个首位 c 和任意后缀均花 t+9+Coin.base K b+T.steps n [c]。`solve` 给出 D3.Frozen 条件接口，仍需同一后端实现 Safe、素数活跃字接受和费用限制，以及剩余全一串与非全一串的合数时限。尚未闭合全域 E3。

## 4. 旧边界回归与新的最小素因子样本

[duo_checks.py](../tools/e3/duo_checks.py) 逐位检查两个半模数的进位，再用独立模幂验证余数递推。小例覆盖 2≤b≤512，对其中所有 b≥8 的素数位长穷举 F(b) 以下因子。还检查二次幂区间两端的费用、旧例、新例和标记。下表的前置 t 为公式复算，位长试除往返数用商和求得，未逐条模拟整张地址表。

| b | 双轨轮数 | 新增 A | 前置 t | 退出原因 |
|---:|---:|---:|---:|---|
|131072|0|0|20578798|位长因子 2|
|131073|0|0|33336870|位长因子 3|
|147503|1|166532421|687570613|第一轨 295007|
|147709|5|814325603|1336154659|第二轨 5908361|
|150827|21|3476585772|4010345404|放行到后端|
|220729|0|0|274229182|位长因子 103|

[DuoCompare.fifth](../tools/e3/DuoCompare.lean) 证明 b=147709 恰在第 5 轮退出。该例原来要扫满 19 轮再回退。新程序在读随机字前拒绝，复算总费用为 1336154662 步。较早的 b=147503 仍在首轮停下，但附加费用比上轮多 30680916 步。

[DuoExample.sharp](../tools/e3/DuoExample.lean) 结合 `exponent_prime` 和 `counter`，证明 b=150827 是素数且 n 的最小素因子恰为 p=25640591=2·85b+1。s=18，g=3，前 21 轮的最大指标是 84，下轮第一个可行指标恰为 85。`residues` 直接核对 1 至 84 的全部指标，`counter` 证明 n 是合数且与 111546435 互素。对应的 Scout.sieve 放行。

[DuoOrbit](../tools/e3/DuoOrbit.lean) 取 K=16384，N=10。两个真实解码值满足 2^163840 v≡19 或 27 (mod n)，模 p 分别为 7146435 和 18252489，平方分别是 14321832 和 2073330，均不为 1。平方再取 12820295 次幂均为 1。这个奇周期排除了任意次连续平方遇到正负一的早退。

[DuoDeadline](../tools/e3/DuoDeadline.lean) 的 `full_cost` 证明新样本的 A=3476585772。`example_reached` 给出同一程序下每个首位和任意后缀的精确计时表达式，保留位长试除的实际往返次数。K=16384、M=131072 是满足入口界的一组参数。对这个输入选择长度 2500 的五列段，可以分清单段与整条路径的时限差异。

| 项目 | 步数 |
|---|---:|
|V(150827)|15166334104|
|五列完整段 C₅(2500)|12289044040|
|单独执行该段的余量|2877290064|
|读入 2b、双轨筛 A 和固定开销 9|3476887435|
|合并后至少超出的费用|599597371|

`example_excess` 以前端安装、M≤150827、观察器放行和该实际字的后端费用至少为上表的 C₅ 为条件。保守超额没有使用位长试除和装帧的正费用。没有把其他候选、其他首位或其他分支的最坏时间相加。其他后端、换底和不同早退方案需重新检验，单个样本没有证明无界素指数反例族。

## 5. 独立复验

工作目录 `${WORKDIR}`，依赖 [work23 验证库](E3-factor.md) 和同版 Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。仅重编本轮模块，未重编整份协作仓库。源码归档中的 22 个 Lean 模块、[duo.sh](../tools/e3/duo.sh) 和 [duo_checks.py](../tools/e3/duo_checks.py) 放在对应的 tools/e3 路径。进入 work24 后使用以下命令。

```sh
set -eo pipefail
mkdir -p logs
export TMPDIR=$PWD/../tmp TEMP=$PWD/../tmp TMP=$PWD/../tmp XDG_CACHE_HOME=$PWD/../cache XDG_STATE_HOME=$PWD/../state
bash tools/e3/duo.sh ../work23/logs/factor.build/lib
python3 -IB tools/e3/duo_checks.py
```

首次隔离运行按 Duo 前缀排除了旧的 DuoBases 依赖，在首个模块即停止。修订脚本后只排除与本轮源文件完全同名的对象文件。最终验证在全新的隔离目录中运行。

本轮源码提交 `R0050`。云端归档 `e3-final24-R0050.tar` 的 SHA256 为 `原校验值已省略`。用 git get-tar-commit-id 核对提交后解到 verified24，逐个比对 24 个文件，并将 22 份 Lean 源码与隔离编译目录中的副本再次比对。归档版回归输出与首次回归逐字节一致。

22 个模块均以严格选项重编并经 leanchecker 内核重放。101 项定理公理检查通过，允许的依赖仅有 propext、Quot.sound 和 Classical.choice。编译日志在 `logs/duo.3Klkgc50`，最终检查点 `${WORKDIR}/checkpoints/verified` 共 53 项，其 SHA256 为 `原校验值已省略`。进入上述 work24 目录后可复核。

```sh
sha256sum --quiet -c checkpoints/verified
(cd logs/duo.3Klkgc50 && sha256sum --quiet -c SHA256SUMS)
```
