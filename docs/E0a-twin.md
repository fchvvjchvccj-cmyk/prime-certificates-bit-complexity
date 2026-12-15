# E0a · 一份四次同余与两个半阶轨道

2026-12-13，任务 `L-prime-certificates-faster-uniform-bit-race`，分支 `研究版`，基线 `R0129`。本轮有两项结果。一份见证可以同时服务两个互素模数，在一族输入上可线性识别。另一个结果给出任意素因子对统一制证第十六轮全部有效包的总分限制。均未闭合 E、F。

## 共享的内容

[算术张量几何原文](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L283) 把独立索引的使用范围和维数放进同一个权重。它提示先找共同数据，再看哪些位置要使用。文中的下界依赖特定的张量限制、项数和误差条件。这里没有建立从双栈到该模型的归约，以下时钟全部由真实指令给出。

[NormShared.joint_iff](../BitRace/Replay/NormShared.lean) 在任意交换环中证明，若 $D-E=4c$ 为单位，则

$$
D,E \text{ 同时为平方} \iff \exists t,\quad (1+ct^2)^2-Dt^2=0 .
$$

正向取 $r^2=D,s^2=E$，由 $(r+s)(r-s)=D-E$ 可取 $t=2/(r+s)$。反向由四次同余推出 $t$ 是单位，分别用 $(1+ct^2)/t$、$(1-ct^2)/t$。同一比值无法同时平方成两个不同的判别式。这里共享的是 $t$ 和 $t^2$，两份分子不同。Twin.different 将这条关系转成两个模数各自的 Orbit，仍需奇素模数、奇输入、互素及两个半阶条件。

取 $D=-7,E=-19,c=3$，令

$$
Q(a,b)=b^4+13a^2b^2+9a^4=(3a^2+b^2)^2+7(ab)^2=(3a^2-b^2)^2+19(ab)^2.
$$

[NormTwin](../BitRace/Replay/NormTwin.lean) 对任意 $n\mid Q(a,b)$ 且 $\gcd(ab,n)=1$ 给出两份根。对 $n>0,\gcd(n,6)=1$，以下三条件等价。

1. 模 $n$ 同时有 $-7,-19$ 的平方根。
2. 存在 $0\le a<n$ 满足 $n\mid Q(a,1)$，即 $9a^4+13a^2+1\equiv0$。
3. 存在 $0\le u<n$ 满足 $n\mid Q(2,u)$，即 $u^4+52u^2+144\equiv0$。

见 [NormTwinRoot](../BitRace/Replay/NormTwinRoot.lean) 和 NormShared.single。第二种表示的分母单位由常数项 1 自动保证，第三种用 $u=r-s$，依赖 6 的互素性。任意第二种表示都满足 $n.\mathrm{size}\le4a.\mathrm{size}+5$。这是必要位宽，一般情况下没有证明总能找到四分之一位长的根。只取局部轨道时不需实际展开分圆因子。若需要模 19 的多项式，可取 [上轮公式](E0a-norm.md) 的 $x=3a^2-b^2,y=ab$，需另核实符号、位宽、装载与后继。

## E0b、E0c 和 F 的实际入口

令 $j\ge4$ 且 $j\bmod18\in\{0,12\}$，

$$n=1+13\cdot2^j+9\cdot2^{2j}=Q(2^{j/2},1).$$

此时 $n\bmod7=2$，$n\bmod19$ 分别为 4 和 17。两阶分别为 3 和 9。这里的模 7 证据走半阶，可以双计。LucasJoint.extra 的另一条路径检查模 7 余数 3 或 5，走满阶。两个入口适用的输入不同。

- [NormTwinParse](../BitRace/Replay/NormTwinParse.lean) 与 [NormTwinWord](../BitRace/Replay/NormTwinWord.lean) 证明按低位在前的输入恰好为 `1000 0^r 1011 0^r 1001`，其中 $r=j-4$，并检验上述余数条件。此族无界，输入位数 $B=2j+4=4(2^{j/2}).\mathrm{size}$。
- [NormTwinMachine](../BitRace/Replay/NormTwinMachine.lean) 从空栈读 n.bits。每位一读一写，A 保存反序输入，第一段零向 B 压 true，第二段零从 B 弹出。溢出或格式错仍读到 EOF，余计数全部清空。出口输入为空、A 为 n.bits.reverse、B 为空。固定表 table 以 go 选择后继。对任意输入 $T\le4B+2$。命中时 $2B+2r+2=3B-10$，见 [NormTwinLimit.hitPrice](../BitRace/Replay/NormTwinLimit.lean)。
- [TwinCredit.interface](../tools/e0a/TwinCredit.lean) 导入 RaceCreditSum，向统一制证交付 $d=9$ 的两个包 $[(7,\mathrm{true}),(19,\mathrm{true})]$，总分为 13。到达后继后，如需输出、换帧、计分和停机，费用均另计。此表不含 toss，不增加证书位。未命中不得拒绝，原样重试也不会创造局部证据。
- 对 $j=90k+18$，命中但 $11\mid n$ 且 $n>11$。composites 给出任意大反例。不能从两份局部证据直接接受，也不能推断模 19 上每个素因子均为正负一。第十七轮双侧门尚未接入。

## E3 的素位长全一回归

[FactorCredit](../tools/e0a/FactorCredit.lean) 只用第十六轮 Good 的实定义。给定 $n\ge2,d>0$、任意素因子 $p\mid n$ 及有效包列表 $L$，设 $S=\mathrm{total}(L)$。每项有 $p\equiv n^i\bmod h$，所以 $h\mid p^{2d}-1$，且 $\gcd(h,n^d-1)\mid p^d-1$。由模数互素得

$$2^S\le (p^{2d}-1)(p^d-1)<p^{3d}.$$

因此所有素因子都满足同一尺寸下界。若 $n+1$ 为二幂且 $d=1$，每个素模数 $h\mid n^2-1$ 都整除 $n-1$，包括 2，于是 $h\mid p-1$。相应地 $2^S\le(p-1)^2$。

[FactorExample](../tools/e0a/FactorExample.lean) 独立验证 E3 提交 `R0130` 的样例 $n=2^{147503}-1$ 有素因子 $p=295007$。任意有效包总分 $S<55d$，当 $d=1$ 时 $S\le36$。另取 $A=724067689613857,C=12869402001$。用内核计算检查 $n-1$ 的三个两两互素块

$$2AC,\qquad(2^{73751}-1)/A,\qquad (2^{73751}+1)/C.$$

每个整除 $n-1$ 的素数幂 $F$ 都落在一个块内，$F^2<2^{147435}$，所以 seed 最多 147434 分。即使只要求这项整除关系，seed 加上所有其余有效包仍比门槛少超过 $14d$，在 $d=1$ 时至少少 33 分。这是有效证据的上限，不计算构造失败所需的步数。未把离线发现的因子当成通用机器的免费输入。

## 复算

源码提交由 `git log -1 -- BitRace/Replay/NormShared.lean` 定位。固定外部依赖为统一制证 `R0052` 的第十六轮及其前轮。先用[上轮记录](E0a-tower.md)中编译 TowerCredit 时的完整 LEAN_PATH、临时目录、PATH 和 opts。三个联合模块上传到运行目录顶层，分别编译和重放，避免跨版本旧模块重名。复验前先核对保存的检查点。

```bash
set -e
sha256sum --quiet -c checkpoints/{NormTwin*,NormShared,TwinCredit,FactorCredit,FactorExample,twin*,factor-credit}.sha256
for m in NormTwin NormTwinRoot NormShared NormTwinParse NormTwinWord NormTwinMachine NormTwinLimit
do
  f=BitRace/Replay/$m
  lean "${opts[@]}" -o "$f.olean" "$f.lean"
  leanchecker -v BitRace.Replay.$m
done
for m in TwinCredit FactorCredit FactorExample
do
  lean "${opts[@]}" -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
python3 -B twin_cases.py
```

7 个本分支模块和 3 个联合模块严格编译、内核重放通过，58 项公理检查只见 propext、Classical.choice、Quot.sound。日志在 logs/{twin,twin-limit,twin-credit,factor-credit}-axioms 和 logs/replay-*。未整体重编。云端 CLI 检出 R0047，prepare 的 logs/live-pair 与前轮 logs/live 相同。

[独立对照](../tools/e0a/twin_cases.py) 覆盖 76109 条位串，含单比特变异。对 499 个与 6 互素的模数枚举两种四次表示和两种根，75 个模数命中。131080 位和 131104 位两例分别计 393230 和 393302 步，未判定大例素性。结果在 logs/twin-cases。后续需评估更多判别式能否共用输入结构，或在无特殊结构时实际生成一般参数，并计失败和恢复费用。
