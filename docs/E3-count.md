# 计数筛、非零短字和二幂段的真实停点

[总览](E3.md) · [首商与偶间距筛](E3-lucas.md) · [按需对照](E3-prefix.md)

本页使用 R0088 的 OrderSample.base 与本分支的旧双栈前端。后来的标记和缩放改变了底数。以下关于抽样字的结果均保留相应入口条件。各机器的费用分别给出。

## 同时处理奇偶间距

令 $F=2^k$ 是从 $n-1$ 自动提取的二幂，$u=(n-1)/F$。若 $n=u+2^j$ 且 $u<2^j$，则 $(2^k-1)u=2^j-1$，从而 $k\mid j$。此时 $n=R(2^k,p)$，其中 $R(t,p)=\sum_{i<p}t^i$，项数 $p$ 恰为 n 中 1 的个数。若 $2\le k<p$，则
$$
 (2^k-1)n=(2^p-1)R(2^p,k).
$$
右侧两因子都正且严格小于 n，故 n 非素。无需 p 素，也无需 k 偶。上一轮 Thirty.odd_family 的 $p>2^k$，都被该筛覆盖。反方向不作断言，保留旧偶间距筛处理部分 $p\le k$ 的情况。

- [CountGap](../BitRace/Replay/Composite/CountGap.lean) 中 recover、count、swapped、catches 证明结构和可靠性。
- [CountInput](../BitRace/Replay/Composite/CountInput.lean) 与 [CountTracks](../BitRace/Replay/Composite/CountTracks.lean) 从原九轨帧取得 n 的 1 和 F 最低 1 之前的零。分别在工作轨 s、p 上标记，保留原数据。
- [CountSeries](../BitRace/Replay/Composite/CountSeries.lean) 每趟各保留每对标记中的后一个，读出两计数的奇偶。遇到不同的更高位就更新比较结果。最后两轨全空。[CountPass.pass](../BitRace/Replay/Composite/CountPass.lean) 对任意原选择带和满足接口的后继给出实际 Runs。
- [CountPlan](../BitRace/Replay/Composite/CountPlan.lean) 中 CountGap.clock、prime_credit、short、rescued 对接从空栈启动的机器。取固定 $K\ge13764$、$b\ge2K$、$H=2K\lceil b/(2K)\rceil$、$D=36H+2$。原筛未截停时先付 $b+27H+1$、Dyadic.work 和旧偶间距筛 D。新增计数筛只在形状匹配时付 $(2+\mathrm{size}(\max(p,k)))D$，其余只付 D。上述总和记 A。命中时 $v=A+3<V(b)$，答案为 false、剩余证书为空。漏筛时 $v=A+2+\mathrm{time}_{尾}(c)$。素数上 credit 扣 $A+1$。以上假设 Tail 给出的真实续算与控制表编码符合定理接口，不提供完整后继。

## 新合数族及其首个请求

[Octave](../tools/e3/Octave.lean) 的 family 对任意固定 $m>0$、任意起点构造
$$
 15\cdot2^s<16x,\qquad x<2^s,\qquad x^8=15n+1,\qquad a=x^3.
$$
令 $m=3^e5^fu$ 且 u 与 15 互素。取 $x\equiv16\bmod225$、$206u\mid x$。中国剩余定理给出等差数列，区间足够宽时必有解。于是 $n\bmod15=8$，与 m 互素，$n\bmod256=17$，$n\bmod103=48$。有 $8s-4\le b\le8s-3$，旧字长 $w=3s-1$，$2^w<a<2^{w+1}$。word 给出确切非零短字。

**同一 n 上的实际前缀**　missed 和 direct 给出轮筛、Sparse、Alternating、自动二幂判别式、旧偶间距筛及新计数筛全部漏过。这里 $F=16$，$n-(n-1)/16=x^8/16$ 不是二幂，WordGate.matchTop 也不匹配。令 $t=\lceil b/(2K)\rceil$，计数机在尾部之前已付 $b+27H+1+(9t+8)D+2$。原四项平方测试目标模 103 分别为 48、10、87、22，均非平方。

**可选的独立平方机**　[OctaveStop.stopped](../tools/e3/OctaveStop.lean) 把 $15n+1$ 作为第五项，命中 $(x^4)^2$。令 $K\ge44220$、$b\ge4K$、$H'=2K(t+1)$。任意字上的精确计费为
$$
 b+27H'+1+5(3(t+1)+3)(36H'+2)+3<V(b).
$$
该机有自己的装载，命中后不做二幂判别式。两台机器的费用不可相加。另一个直接分解为 $n=(x^4+1)((x^4-1)/15)$，两因子都为 1 模 16。R0064 的 Band.Minus.sieve 完整窗口能覆盖这组分解。设这两个因子为 $16i+1,16j+1$，对应窗口偏移为 $\lfloor(i+j)/32\rfloor$，约 $x^4/480$。不能逐项走到该处，也未排除更早的其他命中。模 3 的 keep 仅排除候选，真因子验证才足以拒绝整数。

**幂和认证**　a 的八次幂为 1 模 n，半幂也为 1，四分之一幂为 $x^4\in(1,n-1)$。旧 Prefix.test 先请求 2 时剥除，进入 $e=(n-1)/2,f=c=1,\mathrm{seen}=\mathrm{true}$，不认证。可靠认证器及任何表上均无末次 gcd，Zero.check 拒绝。改用正负根版时，令 $y=a^{(n-1)/16}$。$y,y^2,y^4$ 都不为正负一，$y^8=1$。[OctaveBoot.halt、rejected](../tools/e3/OctaveBoot.lean) 证明实际 Shift.boot 返回 none，任何后续表均无机会进入 walk。先查 $a^8$ 也可拒绝这个低阶字，但该条件本身不能证明 n 是合数。

**条件下界**　有恒等式
$$
15(n-1)=(x^2-2)(x^2+2)(x^2+2x+2)(x^2-2x+2).
$$
故任何素因子 $q\mid n-1$ 都小于 $2^{2s+1}$。若加法链第 i 项为 $(n-1)/q$，则 $i\ge6s-5$。covered 的请求表假设为 Covers，合数上未保证产生这类表。barrier、exposed、late 在同一个字上要求实际工作量至少 $b(i-\lfloor b/30\rfloor)$，此时超出 $V(b)+C$，其中 $C\le b$。exposed 用原字，输出拒绝另需 Implements 及认证可靠。late 可以直接对计数机尾部用这个收费条件。奇商起步时另可用 WordGate.quotient_index 得 $i\ge b-5$。合数请求、跳过幂、压缩表示或不写满余数时需重核条件。

## 云端复核

[octave.py](../tools/e3/octave.py) 在 3 至 99999 的奇数中独立试除，9591 个素数无误拒，40408 个奇合数中旧偶间距筛命中 12 个，新计数筛单独命中 11 个，其中 3 个为新增，第五项单独命中 160 个。另有 8256 组间距与项数对照。3196、3204 位直接计算大幂，后两组按已证八次幂同余约化，轮筛包含到 997 的全部素数。下表是公式求值，未执行完整后继。

| b | V | 计数机前缀 | 独立五项机 | 假设逐项写回时的下界 |
|---:|---:|---:|---:|---:|
| 131076 | 11454555984 | 266464585 | 未达适用位长 | 12312755136 |
| 180004 | 21601792663 | 497913917 | 964883678 | 23220696004 |

复用 [上一轮环境](E3-lucas.md)，云目录 ${WORKDIR}。view5 是 R0088 与本分支依赖的隔离副本，加入六个 Count 模块与 SquareBudget 的全部依赖。主构建 233 项，联合库两次构建分别 435、227 项。下列三次审计共重放 14、1、6 个模块，检查 33、5、3 条声明。严格选项及公理白名单见 [主脚本](../tools/e3/count.sh)、[平方分支](../tools/e3/count-stop.sh)、[正负根](../tools/e3/count-boot.sh)。最后一项只在专用库执行，协作端四个文件保持原样，Zero 同源文件用转引避免重复定义。

正负根对照取自 E0a 工作树当时的暂存版，未把草稿归于其 HEAD。SignedShift、SignedBoot、SignedTrack、SignedCheck 对应 Git 对象依次为 R0141、R0142、5212033、R0143，Zero 与本分支 R0100 相同。归档 e3-boot7.tar 保留云端，仅核验过该快照。

本地提交 R0144 的 13 个运行文件已与云端源码逐字节比较。日志在 logs/phase7/count.KeVvhuI4 下，两个附加审计目录为 stop.Q6ySu5Ke 和 boot.coYSLwPc。清单 checkpoints/phase7/final 的 SHA-256 为 原校验值已省略。新版 F 的到达性见[标记字与首请求](E3-live.md)。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
export E3_LOG_DIR=logs/phase7 E3_PREFIX="$PWD/view5/.lake/build/lib/lean" E3_LAKE_FILE=offline.toml
(cd view5 && lake -f offline.toml build BitRace.Replay.Composite.CountPlan BitRace.Replay.Barriers BitRace.PrefixOrder BitRace.Replay.Composite.SquareBudget)
bash tools/e3/count.sh
# 复现时将下行换成主脚本本次输出的目录
out=logs/phase7/count.KeVvhuI4
bash tools/e3/count-stop.sh "$out"
bash tools/e3/count-boot.sh "$out" e3-boot7.tar
python3 -IB tools/e3/octave.py
```
