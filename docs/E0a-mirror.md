# E0a · 同一遍读入识别前驱与后继二幂

**问题**　能否用确定性二幂判据，去掉单模数算法里代价高的多项式幂？在两侧的一部分输入上可以。只要采用下文两种具体的显式回退，即使逐个输入免费选择较快的一种，仍有无穷多素数使核验超时。

## 对照版本和结论

- 主仓 `R0062` 与协作版 `R0063` 的 18 个 `lean/Race*.lean` 原件已经独立复核。[Route.all_iff](../lean/RaceRouteDecision.lean) 对任意自然数成立。奇数后继 $n+1=2^e u$、$u$ 奇、$b\le3e$ 时，先做模 24 拒绝与单判别式，再求一次 Lucas 迹。模 24 余 7 直接选 $t=3$。其余需搜索时，通过整数前缀的雅可比符号二分选参。该分支不需要分解、抽样或递归制证。未命中时原程序仍调用单模数判据。
- [Mirror.both_iff 与 both_eq](../BitRace/Replay/BothSides.lean) 证明新分流对全部自然数都正确，而且与 `Route.decideAll` 逐输入等值。小表含 0、1 和 2。两份程序计算同一个布尔值，时钟要分别证明。
- [Select.fixed 与 hybrid_iff](../BitRace/EF/Criterion/SingleDyadic.lean) 消去部分回退输入上的找模循环。若 $n^2=1+2^{s+1}(2k+1)$，则 $h\ge2$ 时 $\operatorname{ord}_{2^{s+h}}(n)=2^h$。逐次平方令二进赋值每次加一即得。取 $h=2\,\operatorname{size}(b)-3$。$b\ge65$、模 8 余 3 或 5 时 $s=2$，所得 $r=2^{2\,\operatorname{size}(b)-1}\le2b^2$，满足阶和互素条件。没有把取得位长、构造该模数或计算同余行的费用消掉。
- 主仓本地 `R0064` 另有调节窗口 $H$ 的 `Band.both_iff`，覆盖全部自然数，无需单模回退。其 9 个增量模块单独核验。[BandEscape](../tools/e0a/BandEscape.lean) 导入其中 `RaceBandClock` 做交叉证明，保持独立于本地默认构建。

## 新增的前驱捷径

对 $n>2$、$n\equiv1\bmod4$，令 $n=2^e u+1$，$u$ 为奇数，$F=2^e$。若 $b\le3e$，则 $n<F^3$。从 [choose](../BitRace/Replay/Mirror.lean) 按顺序选底数。

| 输入条件 | 底数 |
|---|---:|
| $n\bmod8=5$ | 2 |
| $n\bmod3=2$ | 3 |
| $n\bmod5\in\{2,3\}$ | 5 |
| 均未命中 | 交还备用判据 |

`choose_neg` 用二次互反律与二的补充律证明 $\left(\frac an\right)=-1$。若 $n$ 为素数，欧拉判别给 $a^{\lfloor n/2\rfloor}=-1\bmod n$。反向只需要 $x=a^u\bmod n$ 满足 $x^{2^{e-1}}=-1$。由 $n>2$ 得非平凡的二幂阶见证，调用 [cubic_power](../BitRace/Replay/Composite/Power.lean) 和既有的 `LargeOrder.hit_iff` 即可。命中 `Hit F u 0` 可先拒绝，漏筛必须继续检查负根。没有奇因子表、外部素性认证、末次 gcd 或额外平方。$F^2>n$ 时仅由二幂阶就足够，判别式可以跳过。

例如 $p=131739\cdot2^{2030}+1$，$p\bmod8=1$、$p\bmod3=1$、$p\bmod5=2$，表给出底数 5。奇部仅用于形成半幂指数。此分支可以避开为 3、43913 取证，也无需找到全部 Lucas 商幂。仍须实际求那一个半幂。241 和 409 则均为素数、二幂门槛满足、表中三项全漏，故不能取消备用分支。

## E0b 与 E0c 可复用的控制器

[MirrorClock](../BitRace/Replay/MirrorClock.lean) 增加首两位和同位段处理，余量耗尽、复制和清栈复用 `Route.table`。对 $n>2$ 奇，首位为 1，次位决定看哪一侧。令 $e$ 为 1 加从第二位起与它相同的连续位数。此值正是两侧较大的二进赋值。一般位串的定义见 `span`，空串为 0，单个字符为 1。

~~~text
读一个选择位，两支共用下列程序
逐位读整数并原样压入 A
  前两位每位给两个配额，之后同位前缀每位再给两个
  首次遇到不同的位起，每位消耗一个配额
  每 K 个配额用 B 上一位表示，余数在有限状态中
  透支时切到只复制状态
读到末端，清空 B，得到 long = (b ≤ 3e)
若 b < 4 查小表，若被 2、3、5 任一整除就拒绝
后继合格时进入迹分支
前驱合格且固定底数命中时进入负根分支
其余进入备用判据
~~~

[Monitor.runs](../BitRace/Replay/ReadMonitor.lean) 和 [dispatch](../BitRace/Replay/MirrorMod.lean) 证明能同时维护任意固定模数 $m>0$ 的余数。状态保存 $(r,w)$，初值 $(0,1)$。每读位 $d$ 就更新为 $((r+wd)\bmod m,2w\bmod m)$。更新编译在同一条读指令的后继地址中。当前 [execute](../BitRace/Replay/MirrorGate.lean) 还保存 $\min(4,b)$，同时实现模 120 和小表。在实际机器中取定 $K\ge5$，无需随机访问。

前端离开时整数带为空，A 为 `n.bits.reverse`（高位在顶），B 为空。后继接收低位余数 $n\bmod120$ 和门槛位。不会免费提供无界整数 $b,e,u$。定位分界、生成商、候选判别式、选参、布置模乘帧及算术都要纳入后端停机前费用 $W$。前端时钟为

$$
P_K=2b+2\left\lfloor2e/K\right\rfloor+2,\qquad
P_{16}\le2b+\left\lfloor b/4\right\rfloor+2.
$$

每读一位和压一位各收一步。B 上的每一个整配额标记各压弹一次，最后一次读空和一次弹空已计入。被小表截获时 $W=0$。[Mirror.Backend](../BitRace/Replay/MirrorReplay.lean) 的 `plan` 有一位选择，须由真实的 `trace` 填充后端。其 `charge`、`extra`、`shortcut`、`mass`、`generate`、`frozen` 给出下表。

| 路径 | 核验总步数 | 结果 |
|---|---:|---|
| 空证书 | 2 | 拒绝 |
| 素数单字位 | $P_K+W+3$ | 接受，制证同价 |
| 素数成功串追加一位或更多位 | $P_K+W+3$ | 同价拒绝，属于 E2 |
| 非素数非空串 | $P_K+W+3$ | 全部拒绝 |
| 模筛命中或小表，非空串，$K=16$ | 至多 $2b+\lfloor b/4\rfloor+5$ | 立即作出结论 |

对确定性一位版，素数成功质量为 1、失败质量为 0。若充分大时每个输入都有 $P_K+W+3<V(b)$，即可同时完成 E 和 F。随机多位版需要另外的选择树。

## 接入双向可调窗口的边界

`Cross.quick_iff` 支持 $u<(FH)^2$，保留 `Minus.sieve` 的试除和乘积候选。在固定表命中时省掉前驱分支找非剩余的搜索。后继分支可直接用 `Band.plus_iff`。`Cross.agree` 给两份全输入判据的结果等价。

`Cross.supply` 证明固定表直接供给 $n\bmod24$、$n\bmod3$，同时 $F=2^e$ 在模 3 下非零。`Band.keep` 还需要生成候选积 $P$ 时的 $P\bmod3$。`Cross.need_product` 对 $n=61,181$，取 $F=4,H=2$，余数同为 61 模 120，奇商分别为 15、45。前驱首个偶积候选各为 2、10，筛的结果不同。若后继要求 A 为空、B 为低位在顶的原整数，`Band.Residue.run` 的 $2b+1$ 步换序仍要计入。只消费高位在顶的流可以省去这次换序。在 `Frame.ready` 入口已经没有整数带，这个读入费不能直接套用。

## 共同的反例与适用条件

[MirrorLate](../BitRace/Replay/MirrorLate.lean) 使用算术级数中素数无穷多，取任意大的 $p\equiv3\bmod8$。有 $e=2$ 且首轮模筛漏过。`Explicit` 要求从指数 1 起步、每个实际指数可分为两个较小已构造指数之和，并对一次未绕回的长行写出开头四分之一的单项系数。允许共享、任意公共非零缩放、任意带符号代表和省略前导零。跨过 $r$ 之前必有某个 $t<r\le2t$。`Storage.any_signed` 证明从 2048 位起，单计那些写入就超过 $V(b)+C$，其中 $C\le b$。

对同一类输入，`Band.late` 给任意大素数，$H>b^2$，所有小系数试除和窗口均不中。若每个小系数至少占一个专属指令位置，则单计 $H-1$ 步也超过 $V(b)+C$。**`Cross.either_late` 已证明两支任意按输入挑选仍违反 `Handoff.E2`**。选择哪支允许免费。证明使用合法两位证书 [0,1]。这个定理不涉及整批代数排除、隐式系数、另一个筛先截获或不同的数学判据。

想缩小 $H$，可先把一个已证奇阶因子并入 $F$。必须保证新旧整除条件落在同一个真因子上，且更新两侧的符号、互补因子同余、奇商和窗口参数。孤立两个“存在某素因子”的命题不能直接相乘。

## 复验与续算

基线 `R0065`，本地 `研究版`，工具链 Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。云目录 `${WORKDIR}`，独立盘，只有输入副本、计算结果、缓存和日志。主体运行 `lake build`、严格编译 `BitRace/PrefixRace.lean`、`bash tools/bit-race-d3/check.sh --replay`。`inputs/e0a-mirror.tar` 来自本地树 `R0066` 的指定源码，SHA-256 为 `04a49d8776e94fc9b4a662d297bb298476a1ff01448e3a908d49b3475892a2b3`。本地工作树在编辑期间一度消失，已由 Git 及本地编辑原稿恢复，当时 10 份文件与云输入副本的哈希全部吻合。

主仓 `R0062` 的 18 个模块按其依赖顺序严格编译、逐个 `leanchecker -v`。Lake 重建时会改变直接编译的对象字节。已把独立严格编译的对象保存在 `checkpoints/isolated40/lib`，逐一复现最早的 18 份摘要，完整清单 `checkpoints/isolated40.sha256`。同样从主仓 `R0064` 取九个增量模块，依次为 `RaceBandFilter RaceBand RaceBandSieve RaceMinusBand RaceMinusRoot RaceBoth RaceBandClock RaceBandResidue RaceBandAudit`，输入 `inputs/e0a-band13.tar` 的 SHA-256 为 `原校验值已省略`。在已构建的本分支工作目录，取其 `lake env printenv LEAN_PATH`，用以下命令逐件核验。增量源码保留在主仓原提交中。

~~~sh
lib="$PWD/.lake/build/lib/lean"
export LEAN_PATH="$lib:$(lake env printenv LEAN_PATH)"
for m in RaceBandFilter RaceBand RaceBandSieve RaceMinusBand RaceMinusRoot RaceBoth RaceBandClock RaceBandResidue RaceBandAudit
do
  (cd ../inputs/band13/lean && lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$lib/$m.olean" "$m.lean") || exit 1
  leanchecker -v "$m" || exit 1
done
mkdir -p "$lib/tools/e0a"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$lib/tools/e0a/BandEscape.olean" tools/e0a/BandEscape.lean
leanchecker -v tools.e0a.BandEscape
~~~

核对点 `checkpoints/band13.sha256`、`checkpoints/BandEscape.sha256` 和 `logs/BandEscape.log`。交叉模块的 5 项声明只依赖标准白名单。没有把外部源码静默并入默认目标。

整包构建完成 515 项，严格入口通过。核对 258 个模块、7526 个声明及 8 项冻结一致性，依赖仅见 `propext`、`Classical.choice` 和 `Quot.sound`。连同审计入口共 259 次内核重放全部通过。云端日志 `logs/build-mirror.log`、`logs/strict-mirror.log`、`logs/replay-mirror.log`，审计目录 `work/.lake/bit-race-d3.fsYdoBoQ`。后续集成会更新工作目录中的源码，已在 `mirror-snapshot` 留下对应的源文件快照。从该目录执行 `sha256sum --quiet -c ../checkpoints/mirror.sha256` 和 `sha256sum --quiet -c ../checkpoints/mirror-audit.sha256` 可核对本阶段。
