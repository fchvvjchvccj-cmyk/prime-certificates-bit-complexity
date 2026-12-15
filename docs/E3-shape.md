# E3 · 等距数的读入预判与固定补筛的局限

命名空间 `BitRace.Replay.Composite.ShapeTest`。承接[任意块长的等距筛](E3-stride.md)。在抽样前读整数，先利用项数与间距的必要条件。两种程序都能安全地拒绝部分合数。即使补上任意预先指定的有限个位长整除条件，仍有无界合数通过底数 2 强测试和所有这些检查。漏筛后的全域时限尚未解决。

## 从素数的必要条件到固定控制表

设 n 为奇数且大于 1。记 b=n.size，r 为二进制中 1 的个数。相邻的 1 都相距 h 位时，

    n = rep h r = (2^(hr)−1)/(2^h−1)，h ≥ 1，r ≥ 2。

[ShapePrime](../tools/e3/ShapePrime.lean) 的 `restriction`、`necessary` 证明 n 若为素数，r 必为素数且 h=r^a。任取素数 p 整除 hr，令 d=hr/p。由 d≤h(r−1)，有 0<2^d−1<n。它整除 (2^h−1)n，故在 n 素时整除 2^h−1。于是 d 整除 h，r 整除 p，必有 r=p。所有 hr 的素因子均为 r，结论即得。

[ShapeDigit](../tools/e3/ShapeDigit.lean)、[ShapeMode](../tools/e3/ShapeMode.lean)、[ShapeSpec](../tools/e3/ShapeSpec.lean) 和 [ShapePlan](../tools/e3/ShapePlan.lean) 实现以下检查。`preserves` 保留旧筛的全部命中，`sound_hit` 证明每个新增命中均可拒绝整数。

* 两项时精确检查 h 是否为二幂。逐轮读取 g=h−1 的 256 进制数字，除最高位外必须全为 255，最高位加一必须为二幂。见 `pair_iff`。
* 更多项时，若 r≤256 则以表检查素性，否则只检查奇性。以表检查 h 模 256 是否属于 r^i 模 256 的集合，0≤i<128。奇 r 的周期界来自 φ(256)=128。还保留原筛的 2≤h<r 条件。
* 间距未确认相同时不能仅凭上述条件拒绝。读入时顺手记录零段长的最低字节、进位与项数摘要。余数不同时放行。没有进位时可以完成判定。两项有进位且低字节不等于 255 时直接拒绝。其余路径才需要重扫，实扫从最低字节开始。见 [ShapePreview](../tools/e3/ShapePreview.lean) 的 `slow_iff`、[ShapeTwo](../tools/e3/ShapeTwo.lean) 的 `forced_hit`、`quick_pair` 与 `schedule`。

## 实际指令与后继

[ShapeRuns](../tools/e3/ShapeRuns.lean)、[ShapeRead](../tools/e3/ShapeRead.lean)、[ShapeFront](../tools/e3/ShapeFront.lean) 的 `insert_guard` 与 [ShapeFrozen](../tools/e3/ShapeFrozen.lean) 的 `compiled` 连接双栈执行、固定有限控制、奇数入口和冻结验证器。令 j 为读入后真正进行的扫描次数。j=0 或 2≤j≤⌈size(b)/8⌉。记 t=ticks b j。

| 路径 | t | 含停机的验证时间 |
|---|---:|---:|
| 读入即拒 | 2b | 2b+3 |
| 重扫后拒绝 | 2b+8(b−1)+5+j(12(b−1)+4) | (10+12j)b−8j |
| 放行到后继 J | 按前两行取 t | t+2+(J.tree n).time z |

读入的 2b 从奇偶首位之后计。其余常数包含奇偶入口和验证尾部。扫描复用原数恢复，不附加控制带。命中时 b≥131072 即有 2048(t+3)≤b²，且 t+3<CM.V b，对任意证书 z 都成立。给定入口编号正确的地址双射，足额燃料返回拒绝且空输出，少一步返回 none。控制表按类型给出有限性，未展开成完整编号清单。

`fallback` 原样传递后继输出与选择串，`unchanged` 保持奇素数逐字接受，`charge` 使素数每次尝试的信用减少 t+1。`valid_of_miss` 仍需后继对素数的覆盖、未命中输入的接受可靠性和证书长度保证。E0c 若接入已经读完 n 的程序，应先证明两个入口相容再扣除重复读入。这里未把后继换成 Focus 或短字制证整机，也未叠加旧 Octant 门禁或未执行的模幂费用。

## 第一族与三项补筛

[ShapeTriple](../tools/e3/ShapeTriple.lean)、[ShapeRough](../tools/e3/ShapeRough.lean)、[ShapeEscape](../tools/e3/ShapeEscape.lean) 与 [ShapeJoint](../tools/e3/ShapeJoint.lean) 给出 `survivor`。取 h=19·3^(k+2)，n=1+2^h+2^(2h)。因 19 整除 h，必要条件失效。但 19≡3^61 mod 256，基础增强筛仍放行。3h 整除 2^h+1，故底数 2 在 n−1 的奇部投影已为 1。所有素因子 p 满足 3^(k+3) 整除 p−1，故能同时避开直到 ⌊b/13⌋ 的试除及任意预设固定轮筛。对足够大的成员，程序实扫至少两轮后交给原后继。

[ExtraRead](../tools/e3/ExtraRead.lean)、[ExtraGate](../tools/e3/ExtraGate.lean)、[ExtraTriple](../tools/e3/ExtraTriple.lean)、[ExtraSystem](../tools/e3/ExtraSystem.lean) 同步累计 (b−1) mod D，D=m+1>1 且与 6 互素。仅当需要重扫、恰有三项且 D 整除 b−1 时，改用只检查两段相等的分支。相等便有 D 整除 h，故 h 不可能是三的幂。两段不等则放行。两路都沿用同样的扫描停止条件，增加静态控制，不另付一次扫描。

[ExtraFrozen](../tools/e3/ExtraFrozen.lean) 将 D=19 实例化到 `patch_insert_guard`、`patch_compiled`、`patch_fallback`、`patch_charge`、`patch_valid_of_miss`。`resolved` 证明第一族全部达到 131072 位的成员在时限内拒绝。

## 任意固定补筛仍会漏过的无界族

[核心定理 Beyond.family](../tools/e3/BeyondRun.lean) 对任意后继 J 和任意界 B，给出同一个 b>B 且 b≥131072 的奇合数，以及下列同时成立的结论。记 L=max(B,size(b))。

1. 每个 1≤x≤L 都与 n 互素。底数 2 强测试在奇部即通过。
2. 每个自由位数 w≥2、目标类 r<8 和单位缩放 s，都存在 i<2^w，使 X=8·(8·(2^w+i)+r)+3 满足 (X mod 64)/8=r，X 与 Xs 都是单位，(Xs)^12 模 n 不为 1。可取 s=R⁻¹。这里只断言抽样与低阶前筛的算术条件。
3. 对所有 1<D≤L 且 gcd(D,6)=1，`combinedHit (D−1) n` 均失败。`run_tail` 对每个这样的 D 给出真正的 `Runs`，从奇数首位之后、两栈空的状态出发，付 `Stride.label b j` 再执行 J，2≤j≤⌈size(b)/8⌉。这也排除了靠有限多个同类整除条件捕尽该族的可能。多张表合成的程序未另编译。

构造见 [BeyondSeed](../tools/e3/BeyondSeed.lean)。取 u=3^k、X=2^u、C=X²−X+1、h=uC、n=rep h 3。由逐次立方，3u 整除 X+1。又 C=(X+1)²−3(X+1)+3 恰含一个因子 3，且 C>3。因而 h 不是三的幂。由 (X+1)C=X³+1 及 C/3 为奇数，3h 整除 2^h+1。结合 2^(3h)≡1 mod n，得到强测试通过。

[BeyondWheel](../tools/e3/BeyondWheel.lean) 利用 C 整除 rep (2u) 3。对该几何和除 3 外的素因子 p，2 的阶整除 6u 却不整除 2u，于是 3u 整除 p−1。对 n 的素因子也有同一界。故输入试除和间距试除可以同时避开。[BeyondPass](../tools/e3/BeyondPass.lean) 证明 size(b)≤3u 且 u≥8 时 C≡1 mod 256，基础筛与补筛都会落空。这里的试除界和第一族的 ⌊b/13⌋ 分开使用。

E0a 可以把这族用作底数 2 强测试通过后的后备路径测试。不能对奇部已为 1 的路径再收取连续平方费用。对于三项数，值得直接在等距扫描中逐位检查 h 是否为三的幂，例如改按 243 进制递推。这还需要新的进位证明和时钟。现有定理没有给出其实现或全域上界。

## 云端交叉核对

[shape_checks.py](../tools/e3/shape_checks.py) 用等比级数恒等式核对逐字节判定，覆盖 32767 个小奇数、1000 个随机输入、进位边界及高位才出现不同的段。小奇数原筛命中 9 个，增强后命中 35 个，未误拒素数。下表为脚本按指令公式复算的费用，未实跑巨大的完整地址表。

| h | 项数 | b | 实扫 j | 模 19 版结果 | 含停机费用 |
|---:|---:|---:|---:|---|---:|
| 131071 | 2 | 131072 | 0 | 拒绝 | 262147 |
| 367 | 733 | 268645 | 2 | 拒绝 | 9133914 |
| 124659 | 3 | 249319 | 3 | 补筛拒绝 | 11468650 |
| 118827 | 3 | 237655 | 3 | 放行 | 10932106，假设后继一步 |
| 2354697 | 3 | 4709395 | 3 | 放行 | 216632146，假设后继一步 |

倒数第二项取 h=163·3⁶。末项为无界族 k=2，显式真因子 rep 27 3。两个漏筛实例都核对了底数 2 强测试，短字自由位分别为 1024、1654，八类均可取 i=0。若另一道筛已经早退，则不再计本表未执行部分。

## 复验

工作目录 `${WORKDIR}`。Lean 4.36.0，lib/tools/e3 依赖上轮 `work19/logs/phase19/stride.build/lib/tools/e3`。三组依次新建隔离目录，使用严格选项、leanchecker 和公理白名单，最终版分别重放 15、5、4 个模块，公理检查 71、27、22 项。以下命令重跑时会产生新日志目录。

```sh
set -eo pipefail
p=${WORKDIR}/rootfs/opt; export PATH=$p/lean/bin:$PATH LEAN_PATH=$p/mathlib/lib LEAN_NUM_THREADS=4;
E3_LOG_DIR=logs/phase20 bash tools/e3/shape.sh lib ../pair11/lib | tee logs/phase20/summary
E3_LOG_DIR=logs/phase20 bash tools/e3/extra.sh "$(head -1 logs/phase20/summary)/lib" ../pair11/lib | tee logs/phase20/extra-summary
E3_LOG_DIR=logs/phase20 bash tools/e3/beyond.sh "$(head -1 logs/phase20/extra-summary)/lib" ../pair11/lib | tee logs/phase20/beyond-summary
python3 -IB tools/e3/shape_checks.py 2>&1 | tee logs/phase20/regression
```

本地提交 `R0203` 的 24 个 Lean 文件和 4 个脚本与云端运行副本逐字节一致。归档 `../e3-final20.tar` 的 SHA256 为 `原校验值已省略`。检查点 `checkpoints/phase20/verified` 的 SHA256 为 `原校验值已省略`。复查原检查点时保留原日志和 summary 文件，重新构建请使用单独的日志目录。

```sh
sha256sum --quiet -c checkpoints/phase20/verified
sha256sum --quiet -c logs/phase20/shape.O6F8Y1WR/SHA256SUMS
sha256sum --quiet -c logs/phase20/extra.LK6Blibt/SHA256SUMS
sha256sum --quiet -c logs/phase20/beyond.Wtpgiw2a/SHA256SUMS
```
