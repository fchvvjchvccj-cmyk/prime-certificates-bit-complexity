# F 的真实可达合数与 Reuse 首项拒绝

[总览](E3.md) · [旧计数机与八次幂族](E3-count.md) · [标记字构造](../tools/e3/MarkedCRT.lean) · [到达、请求与时间定理](../tools/e3/LiveReuse.lean)

对照提交 R0011，使用其中的 Dispatch.Job.block_16384。所有新声明均在 BitRace.Replay.Composite 下。固定 $K=16384,Q=69,M\ge131072$。令 $b=n.\mathrm{size}$、$w=1+\lfloor3b/8\rfloor$、$N=\lceil(b+2)/K\rceil$。后继限额 $23T\le15b^2$ 是一条充分条件。

**结论**　即使固定五次模乘筛已经执行，奇合数仍有任意大的实际到达实例。对下面确定性首项规则，按需判据恰在第一次半幂后因符号拒绝。这个结论可以排除逐步全宽写回的一类实现。还没有满足限时与覆盖条件的完整后继，也没有证明一切实现都超时。

## 从同一个字到恢复后的帧

1. 短字 z 的未标记值为 $y=2^w+\mathrm{word}(z)$。实际写入 $X=8y+3$，不是旧试验中的 y。$R=2^{KN}$，底数为 $a=XR^{-1}\bmod n$。逆元仅描述语义，控制表无需计算它。
2. 已有前端计算指数 2、3、6、12、13。拒绝条件为 $a^{12}X\equiv X\bmod n$，在非单位字上不能擅自约去 X。继续时恢复 Frame.ready，保留 n 和两份 X，清空工作轨、整数带和另一个栈。LiveReuse.ready 使用实际 Job.run 和 Job.Safe，给出该帧到 false 的 Runs。任意安全 Job 的拒绝不意味着它采用 Reuse。
3. 设奇数 n 有互素的约数 $d>1,e>8190$ 且 $de\le2^w$。MarkedCRT.choose 同时要求 $X\equiv0\bmod d$、$X\equiv2R\bmod e$ 和 $X\equiv3\bmod8$。模 $8de$ 的代表可落在长度 $8\cdot2^w$ 的实际区间。LiveReuse.encode 恢复布尔字。
4. 此时 $a\equiv0\bmod d$，任何正幂都不可能在 n 上等于正负一。另有 $a\equiv2\bmod e$。若前筛拒绝，消去 e 上的单位 R 得 $e\mid8190$，矛盾。LiveReuse.reach 因此给出 Dispatch.reached 和总幂失败。d、e 只用于证明字的存在，未向机器提供任何因子。筛掉非单位字可以阻断该构造，但要支付新筛开销，而且下文另有无界的单位字构造。
5. LiveReuse.Bad 仅要求到达、底数处于合法区间及 $a^{n-1}\not\equiv1\bmod n$。LiveReuse.by_factor 可以通过任一已知约数验证最后一项。LiveReuse.composite 从费马同余推出整数非素。前筛拒绝一个低阶字则不能反推整数非素。

### 两族的统一证明

- **LiveReuse.octave** 对所有达到位长的奇数 $15n+1=x^8$ 成立。用 $x-1,x+1$ 各自除去与 15 的最大公约数。结果仍互素且都是 n 的约数，乘积小于 $x^2<2^w$。无需旧字自身仍表示 $x^3$。
- **LiveReuse.spaced** 取 $32767n+1=2^{15p}$，p 为任意奇数，$x=2^p$。$x-1,x^2+x+1$ 互素，因为 $x\equiv2\bmod3$。各自除去与 32767 的最大公约数，所得约数乘积小于 $2^{3p}\le2^w$。这覆盖间距 15 的子族。
- **LiveReuse.unbounded** 对每个 M 和任意位长起点直接给出更大的奇合数、合法 z、Bad 和精确请求报告，不要求 p 素。旧 CountGap、额外平方筛、预求 gcd、因子表均未装入这个 F 前端，不能假定它们已拦截这些字。

### 即使先检查 gcd 也能到达

[LiveReuse.units](../tools/e3/LiveUnits.lean) 令 $n=13\cdot11^k$，任取足够大的 k。用同一标记字构造取 $d=1,e=13\cdot11^3=17303$，使 $a\equiv2\bmod e$。因为 $e>8190$，五次模乘前筛仍然放行。原始 X 与缩放后的 a 都和 n 互素。另一方面 $n\equiv3\bmod10$，故 $a^{n-1}\equiv4\bmod11$。因此每个位长起点之后都有单位字走到半幂符号失败。该族有固定小因子，额外编入模 11 或 13 筛即可拦住，尚未证明对任意固定轮筛都存在这样的单位字族。下文两例还验证了另外两个结构族上的单位字。

## 请求、认证和限时的分界

本轮明确选取 requests tail n，先发常量 2，后续由任意确定性 tail n 生成。合数样本无需计算尾表。此处给出算术生成规则，未声称协作版强制首项必须为 2，未把读取和计算费用置零。

初始 $e=n-1,f=c=1,\mathrm{seen}=\mathrm{false}$。对任意合法首项 $q\ge2,q\mid n-1$，没有 $q\mid f$ 的复用机会。令 $j=(n-1)/q$，$v=a^j\bmod n$。由总幂失败知 $v\ne1$。LiveReuse.trace 证明下表，对任意尾表成立。

| 首项与结果 | 请求指数 | 外部认证 | 停点 |
|---|---|---|---|
| 2 | j | 无 | $v\ne n-1$，符号失败 |
| 其他项，认证失败 | j | q | 认证器拒绝 |
| 其他项，认证成功 | j、q | q | $v^q\not\equiv1$，回验拒绝 |

LiveReuse.half 把第一行接到确定性规则。其余两行仅适用于相应的首项与认证。认证可靠时成功项为素数，失败项可以是合数，计算 j 前未保证 q 素。以上各行均未更新累积积，没进入判零、指数太短或重复复用分支，均无最终 gcd。非法首项则更早停。三行费用不能相加。

若加法链从 1 出发在下标 i 显式产生 $(n-1)/2$，则 $i\ge b-2$。即使允许 $\lfloor b/3\rfloor$ 次免费，其余每次确实花费 b 步时，LiveReuse.budget 得
$$
 23T\ \ge\ 23b(i-\lfloor b/3\rfloor)\ >\ 15b^2 .
$$
LiveReuse.incompatible 对实际 Job.steps 给出必要的严格反向不等式。后继时限从复位帧起算，此处未加上任何旧机前缀或前端 H。该论证不涵盖压缩余数、提前拒绝、只计算所需信息或用其他指数替代半幂的策略。单模数判据仍可作为独立后继候选，需另证装帧后的计时与覆盖。

## 云端回归

[脚本](../tools/e3/live_reuse.py) 调用 R0011 的 marked_order.compare 在实际宽度下重算五次蒙哥马利运算，核对未规范化输出。两例均有 $N=9$。原字与双因子字均通过前筛，新旧底数不同。原字均为单位，表内因子余数用精确模幂得到，检查 $v^2\ne1$ 即足以证明总幂失败。无需显式计算整个大模数的半幂。

| 输入及原字 | b | w | 因子 | 半幂余数 | 总幂余数 | 后继上限 | 全宽条件下界 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 八次幂 s=16385，原字含 4143 个 1 | 131076 | 49154 | 4373 | 834 | 249 | 11204946375 | 11453683032 |
| 间距 15、p=9001，全零 | 135001 | 50626 | 1512169 | 527784 | 811335 | 11886045652 | 12149954999 |

同一 n 的第二个字用 CRT 取得，分别含 16261、17999 个 1。除固定 2 以外，作为独立对照，在奇部中从 3 递增试除得到 3253 和 3，分别测试认证失败、成功再回验失败，以及首项 4 的认证失败。试除程序是实验生成器，未计成免费控制表。样例为算术与费用公式回归，位长无界结论由 Lean 单独给出。

## 三幂提升对照

主工作区 R0108 的 Lift.minus 使用指定的 Minus.base n，Lift.plus 使用 pick n 得到的 Lucas 种子。满足各自条件时可按原定理判断整数，不能把选参保证移植给缩放抽样字。本分支 [LiftReuse](../tools/e3/LiftReuse.lean) 采用该轮前驱强弱根恒等式，在任意 ZMod n 上独立重证并接入 Reuse 首项。未采用后继迹、固定选参的整数判素结论或 Read.run 的整数流入口。

- **negative、exact_cube、recover**　设 $6\mid n-1$，计算 $r=a^{(n-1)/6}\bmod n$。当 $r=n-1$ 或 $(r^2+1)\bmod n=r$ 时返回负一，否则返回实际立方。恒等式 $(r+1)(r^2-r+1)=r^3+1$ 在有零因子的环上也成立。
- **report、on_frame、failed**　沿用真实 Dispatch.reached 的底数。把报告中的半幂请求换成六分之一幂，立方列为局部运算，后续剥除、认证、剩余请求、拒绝或者接受的布尔值逐字保持。Bad 输入仍只申请一个大幂。首项必须是 2，未改变原来不含 3 的路径。
- **cube**　已有实际 Path 且工作轨与常驻轨均已装入短幂的同一个蒙哥马利代表 Z 时，使用 MontGuard.last_mul 的平方、乘常驻值两步，精确花 $2(N+1)((20K+8)N+4)$ 条指令。两个样例的 K=16384、N=9，局部费用均为 58,983,920 步。结束时工作结果为立方的代表，保留常驻 Z，两栈底与整数带均按 Runs 接口交还。该定理不提供从 Frame.ready 到短幂的装载、指数除法、长链、复制、强弱条件比较、常量 R、保存原底数或恢复后继所需布局的指令表。没有将这两次局部模乘当成整条路径的成本。

- 八次幂样例 $n\equiv8\bmod15$ 且 $n\equiv1\bmod4$。前驱缺少因子 3，后继不满足模 4 条件。
- 间距 15 且 p 奇时 $2^{15}\equiv-1\bmod3$，故 $3\mid n-1$。p=9001 时三进赋值为 4。取全零标记字，按实际缩放计算 $z=a^{(n-1)/6}$，模 1512169 的 z、$z^2+1-z$、$z^3$ 分别为 221021、954045、527784。回到 Reuse 时可拒绝此字。若直接用半幂既非正一也非负一的事实，则费马同余在此样例的因子上失败，亦可证整数非素。
- 逐字重现首项 2 必须区分 $z^3=1$ 的剥除、$z^3=-1$ 的保留与其他情况。强条件 $z^2+1=z$ 或弱条件 $z=-1$ 皆能推出立方为负一。在合数环上不能用乘积为零推断某一因子为零。用这两个条件直接替换符号检查会丢路径。若已能通过两次模乘构造立方，则可复用它比较正负一。表示为 $Z=zR$ 时强条件为 $Z^2R^{-1}+R=Z$ 模 n，常量轨和规范化都需要实际费用。
- 若链显式产生 $(n-1)/6$，则 $2^{b-1}\le n-1\le6\cdot2^i$，有 $i\ge b-4$。$b\ge300$ 时仍有 $23b(b-4-\lfloor b/3\rfloor)>15b^2$。此结论由 LiftReuse.budget 证明，仅限制相同写回方式。Read.run 的整数流入口不同，不能把 $2b+1$ 直接接到 Frame.ready。提升的主要潜力是减少强条件下的候选窗口。弱条件必须保留原窗。

## 复现

独立云目录 ${WORKDIR}/view8 用协作提交 R0011 的 BitRace、lean、tools/e3、tools/marked_order.py 等运行文件。沿用 view5 的 offline.toml，新增 ProofSupport 库并指定根 tools.e3.Zero，链接同一固定 Mathlib 缓存。没有修改协作工作树。云端 405 项构建。初版 R0182 在 logs/phase8/live.X6qWnYHQ 核验两个模块及 14 条声明。加入单位族后在 logs/phase8/live.UcJv07Yf 重新严格编译、重放三个模块并检查 15 条声明。单位族提交 R0183。接入三幂后在 logs/phase8/live.cB0TXJpJ 再次严格编译及重放四个模块，23 条声明的公理检查通过。日志 logs/phase8/build、logs/phase8/examples、logs/phase8/combined、logs/phase8/cube。

最终运行提交 R0184。六个运行文件均已用 e3-final8c.tar 对照云端逐字节复核，清单 checkpoints/phase8/final 的 SHA-256 为 原校验值已省略。历史归档 e3-final8.tar、e3-final8b.tar 对应前两版脚本，续算以 final 清单为准。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_PATH="$p/mathlib/lib" LEAN_NUM_THREADS=4
(cd view8 && lake -f offline.toml build BitRace.CompletePrefix BitRace.ReuseOrder)
python3 -IB tools/e3/live_reuse.py view8/tools
E3_LOG_DIR=logs/phase8 bash tools/e3/live.sh view8/.lake/build/lib/lean
```
