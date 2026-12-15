# E3 第三十轮 · 双栈实施与复验

配套[归约和最优性证明](E3-clock.md)。任务为 L-prime-certificates-faster-uniform-bit-race，分支 研究版，源码 R0139。

## 1. 通用整帧程序

命名空间 BitRace.Replay.Composite.Clock。接口见 [ClockRun.lean](../tools/e3/ClockRun.lean)。指定有限状态 Q、初态、列变换 $f:Q\times\mathrm{Row}(w)\to Q\times\mathrm{Row}(w)$ 和每趟末尾的选择 $\mathrm{next}:Q\times\mathrm{Bool}\to\mathrm{Bool}\sqcup Q$。一趟正扫变换所有列，回扫恢复列序。每趟后必取一位，可忽略它。左支交付结果，右支启动下一趟。状态不能在一趟内插入任意子程序。原表从不读取截止字、剩余标记和内部计数。

**列与输入**。$w=9K+2$，实际列宽 $w+1$。从地址零、双空栈、空输出开始，先在控制器中预置一位 true，每读一位便压入缓冲首部，满 K 位就编码成一列。读空后再编码最后的缓冲，即使为空。最高块排在栈顶，每块内部按读入的逆序交给 enc。可用固定长度字段记录有效位数以避免空块歧义。虽然 enc 为 Bits 上的函数，只有长度至多 K 的参数会进入固定控制表。装载器给每列添加 true，逆序逐位写甲栈。总列数 $N=(b+1)\mathbin{\mathrm{div}}K+1$，读入及写栈共 $b+1+(w+1)N$ 步。没有假设免费反序或外部给定 N。见 [ClockLoad.lean](../tools/e3/ClockLoad.lean)。

**标记与耗尽**。选档 J 后固定组长 $G=18J$。控制器保存 $G-1$ 和余额 j，均为 Fin 288。若列中尚有 m 个一，趟前剩余次数是 $j+Gm$。初值 $j=0,m=N$。若 $j>0$，将 j 减一。若 $j=0$，在正扫抹去遇到的第一个一，余额置 $G-1$。同时记录是否还有未抹去的一。由 [ClockMark.spend](../tools/e3/ClockMark.lean) 每趟后编码量恰减一，原数据的变换与不加时钟时完全相同。无待抹标记时可复用一个状态位编码终止。next 给出结果时立即交付，包括末趟。只有 next 仍要求继续且编码量归零时强制拒绝。没有外部 fuel 分支。

**逐指令计价**。复用 [Columns.roundtrip](../BitRace/Replay/Composite/Columns.lean)。双向各读写全部列并各读一次空栈，正好 $4(w+1)N+2$ 步。没有额外跳转，下一条指令抽位。生成器读一位并输出一位，共 $r=4W$，验证器只读取一位，共 $r-1$。$W=(w+1)N+1$，末尾的一是计价余量。选档生成器 12 次读和 12 次写，验证器 12 次读。固定字由高位向低位编码。核心共 k 趟且证书完整时

| 口径 | 精确费用 |
|---|---|
| 生成器 | $\mathrm{setup}+24+kr+1$ |
| 验证器 | $\mathrm{setup}+12+k(r-1)+2$ |
| 证书位数 | $12+k$ |

这里 setup 是装载费。冻结停机指令允许保留两栈内容，故无额外清空步骤。验证器的 2 含尾检和停机。生成器最后的 1 是停机。失败字也完整输出。若要继续其他后继，其时间和栈恢复必须另证。

[ClockPrice.lean](../tools/e3/ClockPrice.lean) 用 $128KN\le129b+128$ 及平方不等式证明，$b\ge2097152$ 时

$$T=4W\cdot288N\le13b^2/20,\quad A=\mathrm{setup}+25\le b^2/64.$$

因 $13/20+1/64=213/320<2/3$，由 CM.two_sq_lt_three_V 和 CM.V_le_U 得 $A+T<V(b)\le U(b)$。实际验证上界可用 setup 加 14 再加 T。阈值点 $N=129$，$D=176678305056$，$T=2826852880896$，$A=21119389$。每个 n、每条证书均按自己的树和同一执行路径付费。

**真实 Code**。[ClockPay.timed_pair](../tools/e3/ClockPay.lean) 使用 Replay.addresses、Plan.gen_fuel、Plan.ver_fuel，同一有限状态表生成两份固定 Code。对任意外部模拟步数 u，给出 u 达到精确时刻才有结果的等式。任意证书都在验证时间界内，缺位在抽位处拒绝，多余尾串只需末尾一次读，错误但完整的字段仍按原核心执行，是否合乎算术语义由 Sound 保证。[Pair](../BitRace/Replay/Pair.lean)、[Timing](../BitRace/Replay/Timing.lean) 与 [Composite.Integration](../BitRace/Replay/Composite/Integration.lean) 给出了旧接口。新证明直接对任意 c 给界，无需先把无限制证书约化成短证书。Tree.mass_one 和 prefix_free 保证所有成功、失败叶组成质量一的前缀自由集。成功至少 12 位，上界 $12+288N$，在素数位长至少 2 时低于冻结预算。

[ClockBridge.reduce](../tools/e3/ClockBridge.lean) 通过 frozen_of_replay 将验时、制证费用和有效性接到同一对机器。全零选择字达到 16 档，任意最大观察内的自然成功可以恢复。有限控制表由有限类型和地址等价给出，未物化巨表。与 b 无关。受限于单向列变换、整帧返回和每趟一位选择，未给任意双栈程序的保时模拟。每趟随机一位意味着不能直接塞入 b 位独立见证。本轮另以专用装载器处理这种后端。

## 2. 真实二幂门与时间切分

命名空间 BitRace.Replay.Composite.ClockField。基于 [ForceLoop](../tools/e3/ForceLoop.lean)、[ForceBill](../tools/e3/ForceBill.lean)、[QuartWire](../tools/e3/QuartWire.lean)、[QuartExit](../tools/e3/QuartExit.lean)。[QuartNine](../tools/e3/QuartNine.lean) 的九阶数字程序仍只提供排程界。二幂门沿用原三轨标准帧，采用同一 12 位选档律和 D，按已知平方费用预先限制程序生成的控制带长度。它是单独的冻结封装，未将三轨双向乘法改写成通用 Core 的单向列变换。

令 $s_i=\min(362,53J)$，$R=(2^{16384})^N$。选档后输入和证书各读 b 位，证书字段低位在先。若 $n\not\equiv1\bmod 2^{363}$，完整字段走旁路。否则将字段 x 原样作为 Montgomery 代表，解码值为 $v=xR^{-1}\bmod n$。执行 $s_i$ 次连续平方。终点的布尔输出在 $s_i<362$ 时一律屏蔽，避免把短链的负一错当满阶证据。测试域内且字段长度正确时，未截断的判据为 $v^{2^{362}}+1\equiv0\bmod n$。

* [ClockField.lean](../tools/e3/ClockField.lean) 将上一轮仅拒绝路径的装载证明提升到含通过与旁路的完整真假语义。
* [ClockDyadic.lean](../tools/e3/ClockDyadic.lean) 证明部分平方链、末判号、屏蔽、弹带和停机。$x<2^b\le2n$，无需额外归一化。此处没有生成已知 v 对应的 x 的算法。
* [ClockGate.lean](../tools/e3/ClockGate.lean) 的 trial 从地址零双空栈运行。frozen_gate 给固定验证 Code，配套生成代码由同一 Plan.gen_fuel 给出。分档仅有固定 4096 项。
* [ClockReplay.lean](../tools/e3/ClockReplay.lean) 的 exact_gate 证明在测试域内，恰当字段长度为 b、$i<2972$ 且未截断判据成立时才通过。rejected 对有任一素因子 $2^{363}\nmid p-1$ 的域内输入证明所有证书均拒绝。此处通过只允许交给后继，**单独当成素性验证会误收**。旁路也只代表保留。

每次平方含控制带的增量为 $N(196616N+4)+2$。53 倍此量不超过 D。令 $A_2=3b+3(3K+2)N+31$。装载、随机字、证书输出、带、判号和停机全计的生成费用至多 $A_2+JD$，验证亦同。$64A_2\le b^2$。gate_time 覆盖相应选档，short 对所有串统一给出严格界，含不足 12 位。53 是保守整平方粒度，余量不跨档借用。此专用封装按本身的实际路径计时，不对其直接套用通用 Core 的 X。若要对齐整档转移，应把每个 53 平方块的观察费向上取整到 D，362 次按 7D 计。

**概率障碍**。第 1 至 6 档截断，7 至 16 档保留。固定本来通过的字段，在测试域内保留率 $2972/4096=743/1024$，损失 $281/1024$。这是对原成功事件的条件概率。事实上未截断 362 平方已能单独装入最大预算，此例用于检验概率转移，没有必要在单用时主动牺牲成功。

素数 p 落在测试域时，Force.prime_dyadic 给负一见证，取 $x=Rv\bmod p$ 可在 b 位内表示。若用生成器独立抽 b 位，则域中多项式至多有 $2^{362}$ 个根，乘以单位 R 后每个剩余类在 $[0,2^b)$ 至多有两个代表。因此单次通过率至多 $(743/1024)2^{363-b}$。证明为纸笔计数。取任意足够大 m，$2^{2^m}+1$ 的奇素因子满足 $\mathrm{ord}_p(2)=2^{m+1}$，故测试域中有无界素数，不能忽略这项障碍。一次尝试至少 b 步，直接均匀猜测在这些素数上必超生成预算。完整长投影若坚持每次平方使用上述三轨实现，$\Theta(b)$ 次平方对应 $\Theta(b^3)$ 费用。未证明其他表示的下界。

## 3. 复验和交接

所有测试与 Lean 验证均在云端完成。

复跑命令在下方。使用隔离构建目录，保留上轮库。最后两行复验已发布的固定检查点。

```sh
set -eo pipefail
cd ${WORKDIR}
export TEMP=$PWD/tmp TMP=$PWD/tmp TMPDIR=$PWD/tmp XDG_STATE_HOME=$PWD/state XDG_CACHE_HOME=$PWD/cache
cd work30
p=${WORKDIR}/rootfs/opt
export PATH=$p/lean/bin:$PATH LEAN_NUM_THREADS=2
bash tools/e3/clock.sh ../work29/logs/quart.build/lib
python3 -IB tools/e3/clock_checks.py
sha256sum --quiet -c checkpoints/verified
(cd logs/clock.R2txhpMN && sha256sum --quiet -c SHA256SUMS)
```

Lean 4.36.0 隔离重编 13 模块，严格关闭隐式变量、将警告作错、逐模块 leanchecker 内核重放和 71 项公理检查通过。只允许 propext、Quot.sound、Classical.choice。未整库重编。脚本核对各档人数、节点和相邻点、整数最优表、费用常数、耗尽与成功同刻。算术脚本为有限回归，未执行物化巨表。

云端工作目录 ${WORKDIR}。日志 logs/release、logs/check、logs/recheck，后两者逐字节一致。源码归档 e3-final30.tar 的两端 SHA256 为 原校验值已省略，与云端 15 个工作文件和 13 个隔离构建源码逐字节相同。20 项检查点 checkpoints/verified 的 SHA256 为 原校验值已省略。隔离目录 logs/clock.R2txhpMN 的 steps/*.sha 亦逐项复验。
