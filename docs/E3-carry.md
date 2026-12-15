# 稀疏进位、两条早拒绝规则与三轨平方

[总览](E3.md) · [实际字与精确剩余时限](E3-semiprime.md) · [复验脚本](../tools/e3/carry-check.sh)

本轮采用 BitRace.Replay.Composite.CarryTrap 命名空间。F 的时限沿用 R0021，K=16384，M≥131072，$b=n.\mathrm{size}$，$w=1+\lfloor3b/8\rfloor$，$N=\lfloor(b+K+1)/K\rfloor$。原始标记整数 $X=8(2^w+i)+3$，恢复帧上的底数 $a=XR^{-1}\bmod n$，$R=2^{KN}$。仍未构造满足 E3 的整台机器。

## 在投影前排除两类整数

[CarryGate](../tools/e3/CarryGate.lean) 只处理形如 $n=2^m(2^k+1)+1$ 且 $m,k>0$ 的输入。定义 $T(x,y)$ 为 $y/\gcd(x,y)$ 偶。命中以下任一条件即可拒绝整数，因子不用展开。

| 检测 | 取 g | 真因子及理由 |
|---|---|---|
| $T(m+1,k)$ | $\gcd(m+1,k)$ | 模 $2^g+1$ 有 $2^{m+1}=-1$、$2^k=1$，所以 $n=0$ |
| $T(k-1,m)$ | $\gcd(k-1,m)$ | 模 $2^g+1$ 有 $2^{k-1}=-1$、$2^m=1$，所以 $n=0$ |

约去 g 后两数互素，后一商为偶数时前一商必为奇数。first、second 给出整除和真因子边界，safe 保证不误拒素数。第二组 $k=1$ 时不会命中。读取两个置位位置、求最大公约数与检查商仍需编译为双栈程序。可以提前退回拒绝状态，不能把这次优化直接计作已节省的步骤。

[CarryTrap](../tools/e3/CarryTrap.lean) 的第一族说明加入这条规则会改变最慢路径。给定任意固定奇轮模 W，选任意大的 $3\varphi(W)$ 倍数 L，取 $m=9L-1,k=20L$。所得 n 与 W 互素且 $2^L+1\mid n$。通过 CRT 使实际缩放字在该因子上等于 2，阶恰为 $2L$。因 $3\nmid n-1$，总幂失败。原前筛放行且升阶要走满。caught 证明新门必然拦住它。这里无须承诺该底数与全模互素。

## 两个筛都放行的合数

[CarryEscape](../tools/e3/CarryEscape.lean) 改取充分大的偶数 u，定义
$$
  f(u)=2^{3u}+2^{u+1}+1,\quad m=u+1,\quad k=2u-1,\quad b=3u+1.
$$
两个指数均奇，所以两个门均未命中。取 $d=43+13\,\mathrm{size}(b)$。window 证明 $8d\le u$ 及 E0a 丢层窗口的全部数值前提，包括 $3d+2\le m$、$2m\le k+3d$、$2k+7d+2\le5m$ 和 $k\ne2m+2$。仅在前端与这些已检查的条件下讨论旧路径。

[CarryStrip](../tools/e3/CarryStrip.lean) 对主仓第七轮的 Strip.sieve 直接作证。默认 decideAll 的跨侧分支要求 $n\equiv3\bmod4$，这里 $n\equiv1\bmod4$，所以单独测把筛独立前置的版本。令 $F=2^{u+1}=4a_0$，$n=8a_0^3+4a_0+1<F^3$。首行和末行的四个候选全部落空。

* 首行 $z=F+2$ 的判别式为负。第二项 $z=F+2+F^2$ 的判别式严格夹在 $16a_0^2+3a_0+2$ 及其后继的平方之间。
* 末行给出 1 和 $F-1$。后者若整除 n 则整除 $8n\equiv17\bmod(F-1)$，与 $F-1>17$ 矛盾。

两种存在性分别使用不同参数序列。

1. Escape.joint 对任意固定奇 W 及任意位长下限有效。先使 $f(t)\equiv4\bmod W$，再令 $f(s)\equiv f(t)\bmod Wf(t)^2$，使 $f(t)$ 与商互素。最后保持这两个因子并扩大字空间。使用非单位字的 CRT 构造，额外互素检查会拦下该字。
2. [CarryUnit](../tools/e3/CarryUnit.lean) 和 [CarryWatch](../tools/e3/CarryWatch.lean) 的 Watch.joint 在任意位长下限上直接选全零字。它过互素检查，但有固定因子 15161。试除含该因子的轮筛会拦住这一族。没有把前一族对 W 的任意性迁移过来。

### 全零字的消元证明

取 $C=79377633425023820346884405473$，j 为 $15160$ 与 $\varphi(C)$ 的任意充分大公倍数，$u=1512+16384j$。此时 $X=2^{1705+18432j}+3$。若 D 同时整除 X 和 n，令 $Y=2^u\bmod D$。则
$$
 Y^3+2Y+1=0,\qquad 2^{32}Y^9=3^8 .
$$
由第一式 $Y^9=-12Y^2+10Y+7$。Unit.divisor 通过整系数恒等式消元，得到 $D\mid C$。而 $f(u)\equiv f(1512)\bmod C$，后者与 C 互素。故 X 和缩放后的 a 均为单位。Unit.residue 给出模 15161 的 $X=8268,R=6786,a=6449$，且 $15161\mid n$。该底数的 15160 次幂为 1、3032 次幂非 1，$5\nmid n-1$，所以总幂失败。全零字在这个同余族上确实通过低阶前筛。

## 拒绝点、控制带和精确收费

旧程序先算 $v=a^{(2^k+1)2^{u-d}}\bmod n$。总幂失败意味着 $v^{2^{d+1}}\ne1$。所以从起点到 d 次平方的每个结果都不等于正负一。full 直接对 SignedBoot.rise 递归，记录恰 d 次平方后返回 none。Watch.joint 对融合版另证起点标志为假、used 恰为 d、末次双标志为假、控制带恰好耗尽。平方前的起点比较必须由调用者处理。

[CarrySweep](../tools/e3/CarrySweep.lean) 的 Clock.one、observed 和 batch_over 分别接第九轮单平方、保留每轮检查的平方链、投影末段批量平方。Watch.fused 直接接 LucasWatch.untilSign。给定真实布线、从 Frame.ready 进入三轨入口的 Enters 证明以及出口续算时，Clock.unique 和 join 用同表运行树唯一性把账单落实到该字上的 Job.steps。不需要另假设每次写满一行。转帧和控制带装载并未自动证明。

* 一次三轨平方 $B=(12K+8)N^2+4N$。批量或融合版每次另有一次 getB。若起点未命中且最多做 d 次，控制带为 $d-1$ 个 true 和一个 false，再接旧尾 B₀。提前停止用了 h 次，未读位数为 $d-h$。
* Watch.final_height 给出平方段出口双栈总高 $(3K+2)N+1+|A_0|+d-h+|B_0|$。它是段出口高度，后续若清栈还需计费。起点就拒绝的分支未进入 untilSign。
* Clock.too_many 同时使用固定前端下界、$b+2\le KN$ 和 $H+T+1\le V(b)+c+w$。$c\le b$ 时，**902 次**该宽度的完整三轨平方已经超出精确剩余时限。902 是充分排除值。该证明仅约束指定排程。
* Watch.joint 在同一可达字上保证 $u-d\ge902$ 且 $d\ge902$，两段任选一段按上述实现即触及障碍。两个下界不用相加。阈值 $b>2^{66}$ 用来保证第二段也够长，有限样例不承担这一证明。

## 新单投影路径

E0a 的 EuclidStrip.Single.test 要求 $n\equiv3\bmod4$，q 为奇素数。旧族不能进入。Watch.final_check 对任意 $n-1=w'q^{d+1}$ 和 Bad 字证明，$y=a^{w'}$ 在 $0\le i\le d$ 上满足 $y^{q^i}\ne1$，且末次回验也非 1。若先行的 via 放行，不能靠提前遇 1 省去回验。未用逐层 rise 为新判据收费。

[独立回归](../tools/e3/single_checks.py) 选 $n=2\cdot3^{82870}+1$，131347 位，真因子 13043，$s=0,q=3,r=82669,d=200,v=2$，$n+1=4u$ 且 u 奇。满足立方界和 $3\cdot2^{44+13\,\mathrm{size}(b)}\le3^{d+1}$。余类筛十候选含三次实际开方，全部落空，s 为零免迹。投影指数 $2\cdot3^{82669}$ 有 131029 位。偏移 0 至 7 分别覆盖八类 $(X\bmod64)/8$，均为单位且过前筛。模因子回验余数依次为 3580、9931、5713、2371、4624、9980、7968、1177。每类保留一个样本只用于检测具体按类筛选。真实选参、q 认证、搬运、末次回验的机器排程和完整预算仍待证明。

[旧分支回归](../tools/e3/carry_checks.py) 中 $u=43708$，131125 位，因子 20101。偏移 0、1、全一字均为单位。三者总幂模因子余数为 8933、664、9287。此例 $d=277,N=9$，单平方 15925932 步。末段仅 277 次，共 4411483164 步，未含控制与比较，不能单凭此段套用 902 次结论。若投影后段采用 LucasSweep.batch，43431 次含控制带读取合计 691679196123 步。大样例的长幂均用真因子验证失败，没有额外把因子输入机器。小参数扫描另检查了 64000 对指数及 317 个两行筛实例。

## 第十轮的停点和清带

[CarryClean](../tools/e3/CarryClean.lean) 的 Watch.count_eq 对所有模数、起点和预算逐步证明 squares 与 LucasWatch.count 等值。起点先检查正负一，在两者都未命中且至少剩一次平方时，cost_both 同时覆盖保留控制带尾与清带两个出口。设最大次数为 L，实际执行 h 次，两种开销分别为 $h(B+1)$ 和 $hB+L$。后一种恢复原 B 栈，结果仍在 A 栈。独立 inspectFrame 起点扫描另需 $(12K+8)N+4$ 步。若起点命中或预算为零，不能直接启动至少一次平方的循环。clean_over 要求 $h\ge902$，并从真实 Runs 和 Enters 推出精确时限失败。没有仅凭 L 推断超时。

## 依赖与复验

本地提交只收录 E3 源码、复验脚本和本文。上游模块从以下指定版本提取，隔离放到云端 view10w（基于前轮 view9），不会改动其他工作树。

- 协作仓库 R0019 的 BitRace/Replay/{Zero,SignedShift,SignedBoot}.lean。E0a 在 R0136 的 rise 递归也作了源码对照。
- 主仓 R0020 的 RaceStrip{Probe,Row,Ladder,Scan} 与第七轮云端验证版本逐一对比，忽略 CR 行尾差异，重查 strict.sha256。E0a 另使用 EuclidStrip 名称。Single 算术回归依据其 StripPower.lean，读取时 SHA-256 为 dad1396b07024b42a1747942d42e00a53c0da169f77ba7684b6f83bd2cef9843。
- 主仓 R0137 的 lean/Lucas{Sweep,Watch,Rise}.lean。前两份取本地快照后与该提交对照一致。三个入口均在云端重新严格编译并内核重放。第九轮 R0024 只用于较早的单平方接口验证。
- 未取得 R0138 的 SignedRace 原文。这里的所有费用结论基于实际导入的 ExactRace，未对新版正负根制证成功率作假设。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_PATH="$p/mathlib/lib" LEAN_NUM_THREADS=4
export E3_LOG_DIR=logs/phase10
(cd ${WORKDIR}/lean && sha256sum --quiet -c ../checkpoints/strict.sha256)
(
  set -e
  cd view10w
  export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
  for src in BitRace/Replay/Zero BitRace/Replay/SignedShift BitRace/Replay/SignedBoot lean/LucasSweep lean/LucasWatch lean/LucasRise
  do
    name=${src#lean/}
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ".lake/build/lib/lean/$name.olean" "$src.lean"
    leanchecker -v "${name//\//.}"
  done
)
bash tools/e3/carry-check.sh view10w/.lake/build/lib/lean logs/phase9/lucas.build/lib
```

E3 本地提交 R0036。e3-final10.tar 中 11 份运行文件与云端逐字节一致。八个新增模块均已严格编译及内核重放，54 项公理检查通过。最终日志在 logs/phase10/carry.yvGIOaDU，复核清单 ${WORKDIR}/checkpoints/phase10/verified 的 SHA-256 为 原校验值已省略。
