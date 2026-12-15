# E3 单判别式机器与最长漏筛路径

[总览与数学判据](E3.md) · [整机接口](../BitRace/Replay/Composite/DyadicPlan.lean) · [对抗输入](../BitRace/Replay/Composite/Reach.lean)

本地代码提交 `R0187`，分支 `研究版`。在仓库根目录执行 `lake build BitRace.Replay.Composite.Reach`。下文省略命名空间 `BitRace.Replay.Composite`。

**已证边界**　给定任意固定的合法后端，`Dyadic.plan` 在同一张控制表上从整数带、空工作栈开始，先做固定筛和一次二幂判别式。命中的充分大奇合数在所有证书上严格快于 $V$。即使固定筛包含轮筛和稀疏筛，仍存在任意长的奇合数会付清最长判别式费用再进后端。后端的实际运行树、全部漏筛路径的预算、素数覆盖和 F 端收益尚无同时成立的实例。

## 可选的三个入口

固定 $K>0$，记 $b=n.\mathrm{size}$、$B=2^K$、$t=\lceil b/(2K)\rceil$、$H=2Kt$。帧按最低位列在栈顶排列，各轨每列各一位，采用 `Affine.book` 给定的固定编码。两栈下方不可另存数据。所有专用算术阶段均不取选择位。

| Lean 入口 | 数据和假设 | 漏过后的状态 |
|---|---|---|
| [Radix.verify](../BitRace/Replay/Composite/Clock.lean) | $1<n=Fu+1$，$F>0$，A 含八轨 $F,u$ 和六条清零轨，B 空 | 还原原帧，整数带和证书不变 |
| [Radix.Pre.verify](../BitRace/Replay/Composite/Front.lean) | $0<F<n$，A 含九轨 $n,F$ 和七条清零轨，B 空 | 保留 $n,F,\lfloor(n-1)/F\rfloor$，六条临时轨清零，B 空，两条输入带不变。除不尽同样放行，后端不能假设商精确 |
| [Dyadic.plan](../BitRace/Replay/Composite/DyadicPlan.lean) | 由 OddPlan 处理首位和偶数。奇数直接从尾串和空栈提取最大二幂因子，1 在固定筛处拒绝 | 整数带耗尽。其余奇数交给后端时九轨保存 $n,F,u$，其中 $n=Fu+1$，$u$ 奇，B 空，证书未读 |

两个预装版的 `verify` 都是冻结 `loop` 对每个燃料值的等式。命中时无须后端运行假设，`hit_clock` 和 `Pre.reject` 给出前缀费用加 2 的停机阈值。未命中时在最后一次空读之后直接执行后端首指令。`Affine.Path.dispatch` 和 [Dispatch](../BitRace/Replay/Composite/Dispatch.lean) 将后端有限状态嵌入同一张实际指令表。这里的终止后端必须自行决定完整检查结果，漏过本身没有素性含义。

## 逐指令证明

[Affine](../BitRace/Replay/Composite/Affine.lean) 把固定组整数仿射式编译成二进制列操作。常数只进入初始进位。读入列向量 $d$ 时，把当前进位与线性部分 $L(d)$ 相加，低位写出，向下取整除以 2 后传给下一列。有限的指令阶段、列向量和坐标集合给出与 $b$ 无关的进位界。最终进位给出整式除以 $2^H$ 的向下取整，故负差可以直接检查。输出向量只保留低 $H$ 位。固定表可能极大，证明没有给出可在现实内存装载的建议。

[Radix](../BitRace/Replay/Composite/Radix.lean)、[Advance](../BitRace/Replay/Composite/Advance.lean) 和 [Stream](../BitRace/Replay/Composite/Stream.lean) 证明每轮三个往返。第一次将源和标记乘 $B^2$，溢出给出最高双块 $d$ 和结束标志。第二次对候选数字并行试减。第三次写回选中的商位、根位或累加乘积。除法取最大 $i<B^2$ 使 $iF\le B^2r+d$。开方取最大 $i<B$ 使 $i(2Ba+i)\le B^2r+d$，其中 $a$ 为根前缀。每轮完整扫描，标记从 1 开始，机器没有预装 $t$。每个 $w$ 轨往返收费 $4wH+2$，包括两次读空。

[Discriminant](../BitRace/Replay/Composite/Discriminant.lean) 计算 $s=(u-1)\bmod F+1$、$p=\lfloor(u-1)/F\rfloor$。利用 $s\le F$ 且 $s\le u$ 得 $s^2\le Fu<2^H$，避免为平方增加一倍帧高。仅当 $p>0$ 且 $4p\le s^2$ 时才开方。零余数等价于 $d^2+4p=s^2$，模 4 推得同奇偶，`parity` 消掉另一次奇偶扫描。负差不能按自然数截断后再验平方。[Prelude](../BitRace/Replay/Composite/Prelude.lean) 和 [Checked](../BitRace/Replay/Composite/Checked.lean) 加入保存原数的第九轨和一次带余除法。

| 执行路径 | 八轨往返数 | 九轨往返数 |
|---|---:|---:|
| $F$ 不整除 $n-1$ | 不适用 | $3t+3$ |
| 整除，积为零或判别式为负 | $6t+4$ | $9t+6$ |
| 开方后命中或漏过 | $9t+5$ | $12t+7$ |

乘以各自的 $32H+2$ 或 $36H+2$ 即得算术费，已含清理。$b\ge2K$ 时，八轨有 $K C_8\le759 b^2$，九轨有 $K C_9\le1147 b^2$。分别固定 $K\ge9108$ 和 $K\ge13764$ 即可保证 $12 C_i\le b^2$。`Pre.budget` 给出 $12T\le7b^2$ 时 $C_9+T<V(b)$，其中 $T$ 须含所有其他费用。固定宽度得到可调二次系数。每个模乘独立重跑这一类算法仍可能使整链达到三次。

## 从空栈开始的 E0c 账单

[Loader](../BitRace/Replay/Composite/Loader.lean) 和 [Dyadic](../BitRace/Replay/Composite/Dyadic.lean) 的有限状态记录尾串是否已遇到首个 1、读入列数模 $2K$ 和可选的固定筛状态。首个尾串 1 在 $F$ 轨上置位，后续只复制原数。读到 EOF 后补齐零列。在 B 上写 $9H$ 位后整栈倒入 A，空读触发下一阶段。装载费
$$A=(b-1)+1+9H+18H+1=b+27H+1.$$
这张表在倒栈后才分派固定筛的结果。旧版 `Screen` 命中只需 $2b+2$，两种调度不能混计。

令 $C=C_9$，$T(c)$ 为后端重放树花费，含核心停机。`Dyadic.clock` 给出奇数整机对任意证书 $c$ 的精确费用。

| 分支 | 核验总步数 |
|---|---:|
| 固定筛拒绝或输入 1 | $A+3$ |
| 单判别式拒绝 | $A+C+3$ |
| 进入后端 | $A+C+2+T(c)$ |

其中 2 为 OddPlan 首读和重放尾检。$K\ge13764,b\ge2K$ 时前两行严格小于 $V(b)$。对任意固定后端，`Dyadic.exact` 证明 AllNonprimes 等价于存在统一起点，对所有未命中的大奇合数和后端每个完整叶 $z$ 有
$$A+C+\operatorname{ticks}(z)+|z|+3<V(b).$$
任意截断和尾串由重放树支配性覆盖。配合 `unrestricted` 也适用于 Nonprimes。素数的接受位不变，`prime_credit` 证明后端相对整机的收益扣除恰为 $A+C+1$，未证明扣费后仍有正收益。

## 最长前缀可达

[DyadicFamily](../BitRace/Replay/Composite/DyadicFamily.lean) 证明任意奇素数立方漏过二幂单判别式。因为 $p^2+p+1$ 奇，$F$ 整除 $p-1$，故可用 `cube_miss`。对任何固定轮模数，还能同时漏过轮筛与稀疏筛。简单命中例为 $(F+1)(2F+1)$，$F$ 为至少 4 的二幂。这组例子本身会被含 3 的轮筛截住。

[Reach](../BitRace/Replay/Composite/Reach.lean) 的 `both` 和 `attainable` 解决了这个限制。给定正奇模数 $m$ 与位数下界，取足够大的二幂 $T>16m$，令 $F=T^2$，$n=(Fx+1)(2Fm+1)$。两族都满足 $n\equiv1\pmod m$，$u=(n-1)/F$ 为大于 1 的奇数，故装载器确实选中 $F$，且轮筛与稀疏筛都漏过。

* 取 $x=m$，有 $s=3m,p=2m^2$，判别式为 $m^2$。完成开方后拒绝。
* 取 $x=m(F+3T+3)$，有 $s=m(3T+5),p=2m^2(F+3T+3)+m$。此时
  $$s^2-4p=[m(T+3)]^2-(8m^2+4m).$$
  令 $a=m(T+3)$，由 $8m^2+4m+1<2a$ 可知判别式严格介于 $(a-1)^2$ 和 $a^2$ 之间。机器走满开方后漏过。真实分拆的进位为 $m$。

两族在任意预定长度下界之上都能达到 $C=(12t+7)(36H+2)$。漏过时还要付实际 $T(c)$。此结论针对该固定前缀，不能推断其他算法一律超支。立方门槛内另有 `no_witness` 说明漏过的合数不可能提供对应二幂阶见证，但实际核验失败仍须计时。

## 给 E0a 的接口

[Joint.lean](../tools/e3/Joint.lean) 是可选的跨分支核验文件，依赖 E0a 的 `R0188`。已证明 `Joint.equivalent` 将一般阶判据中的数学判别式换成九轨输出位后等价于 `LargeOrder.Pass`。`Joint.verify` 在 `strip` 实际返回的 $F$ 上给出冻结循环与 `LargeOrder.hit` 的逐燃料等式。保留因子表认证、全部模幂、剥除、立方门槛和互素性要求。这次核验没有把上述操作编译成一台完整后端。

若 $F$ 已独立取得，先做单判别式可在命中时跳过投影和阶认证。若 $F$ 依赖实际底数的剥除，产生它的计算已经发生，不能把该项从账上扣掉。九轨版交接不保留栈底数据。跨入带分隔符的模乘帧、保存底数以及失败后续算都需要另证。一般阶不能套用只有素数幂可用的免 gcd 桥接。

## 云端核验与续算

在独立数据盘 `${WORKDIR}`、Lean 4.36.0 和原锁定 Mathlib 上复核。Git 归档 `R0187.tar` 的 18 个代码与脚本文件逐个对照运行副本，统一换行后全部一致。旧阶段摘要引用了旧的 `tools/e3/check.sh`，所以本次云端仅将新脚本放在 `tools/phase2/check.sh`。从新提交另建运行目录时直接用 `tools/e3/check.sh`。依赖环境沿用 [首阶段云端说明](E3.md#云端复现与交接)。

全量审计目录为 `logs/phase2/run.8mSeUWhZ`，日志为 `logs/phase2/audit-final`。185 项构建、26 个模块的三项严格选项与内核重放、66 项公理检查均通过，退出码为 0。早一轮脚本在生成摘要时命令有误，已修复并从头复跑。只允许 `propext`、`Classical.choice`、`Quot.sound`。最终检查点 `checkpoints/phase2/final` 的 SHA-256 为 `原校验值已省略`。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_NUM_THREADS=4
for file in checkpoints/phase2/{final,joint,tests,reach} logs/phase2/run.8mSeUWhZ/SHA256SUMS
do
    sha256sum --quiet -c "$file" || exit 1
done
E3_LAKE_FILE=offline.toml E3_LOG_DIR=logs/phase2 bash tools/phase2/check.sh
python3 -IB tools/e3/radix.py --products auxiliary/products
```

[radix.py](../tools/e3/radix.py) 在云端按整式的有符号终进位重新选位，小输入另与直接枚举乘积分解核对。共 14,847 组小输入含不整除情形、64 组最长路径和 18 组大块宽边界。旧 E0a 样例也重验了底数 2 路径。以下是 $K=4$ 的指令公式代入，八轨和九轨均从预装帧起算。最后一列从空栈开始，取轮模数 105 并联稀疏筛，计至后端入口或核心拒绝前，已加重放尾检，尚需加 $T(c)$ 或拒绝的 1 步。

| E0a 样例 | 传入 $q$ 的单判别式 | 八轨 | 九轨 | 自动选取的 $F$ | 自动二幂路径及费用 |
|---|---|---:|---:|---:|---:|
| 67 位素数 | 漏过 | 133748 | 225678 | 2 | 进入后端 227692 |
| 67 位合数 | 漏过 | 133748 | 225678 | 2 | 轮筛命中 2014 |
| 105 位半素数 | 命中 | 469766 | 705950 | 4 | 进入后端 535620 |
| 222 位三因子数 | 漏过 | 1233240 | 2081028 | 64 | 进入后端 2087301 |

105 位样例在 $n<q^3$ 内，222 位样例在外。前者若事先有 $q$，命中可省去该投影与阶检查的 117 次二进制模乘。自动二幂入口无法省掉同一笔计算。上述块宽低于定理门槛，不能从这一小表推出大输入性能。完整记录在 `logs/phase2/radix-results`。

### 跨分支交叉核验

只从 `R0188` 导出下列九个模块至 `e3-joint487.tar`，未修改 E0a 工作树。已用 Git 对照到 `R0096`，这些依赖及 Witness 内容未变。云端 `joint487` 是 E3 已构建库的独立符号链接视图，包含根模块 `BitRace.*` 和 `BitRace/`。依赖按下列顺序在此视图独立编译，使用 `joint487` 内的新模块和 E3 的共同依赖。复核入口单独通过严格编译、内核重放和两个定理的公理检查，见 `logs/phase2/joint`、`logs/phase2/joint-replay`。以下命令沿用已就绪的视图，另建目录时先在空的 `joint487` 内建立视图并解开该依赖归档。

```bash
export LEAN_PATH="$PWD/joint487:$PWD:$PWD/.lake/build/lib/lean:$p/mathlib/lib"
(
    set -e
    cd joint487
    for name in Window Bands Signs Residue Order Binary LargeOrder Strip Decision
    do
        src=BitRace/EF/Criterion/$name
        lean -o "$src.olean" "$src.lean"
    done
)
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o tools/e3/Joint.olean tools/e3/Joint.lean
leanchecker -v tools.e3.Joint
```
