# E3 短字迟拒绝、实际剥除与固定余量

[研究总览](E3.md) · [双栈计时基线](E3-machine.md) · [共享树下界](../tools/e3/SharedPath.lean) · [末字下界](../tools/e3/LastWord.lean)

本地提交 `R0204`，基线 `R0205`。下文定理省略命名空间 `BitRace.Replay.Composite`。令 $b=n.\mathrm{size}$、$w=1+\lfloor3b/8\rfloor$，原短字取 $0\le i<2^w$，$a=1+i$。这里把字宽作为研究参数，未假定这个宽度已完成 F 端成功率证明。

**主要结论**　存在同一个任意长奇合数与合法短字，使自动二幂判别式走满开方后漏过，主幂通过，平衡共享树对认证表的每种排列都要做任意多次模乘，实际阶却只有 12。单独缩小字域不能消除这类最坏拒绝路径。另一个家族使用最大合法底数，能避开全零高位筛。两种新筛分别消掉了这些特定路径。全域 E3 仍需一个满足后端费用义务的固定程序。

## 三组输入不能混算

| 输入 | 自动二幂前缀 | 底数和主幂 | 实际阶和退出点 |
|---|---|---|---|
| $a^3-1$，$a\equiv2\pmod9$ 且偶 | $F_2=2$，跳过根，漏过 | 短字合法，主幂通过 | 阶为 3。给定 $F=n-1$ 先查 $q=3$ 的 gcd 会失败，真实剥除后先查立方门槛就失败 |
| $(a^2+1)(a^3+1)$，按下文选取 $a$ | $F_2=X^6$，开方走满，漏过 | 同一个 $a$ 可取，主幂通过 | 阶为 12，立方门槛失败，平衡树的根处支出无界 |
| $R_p=(4^p-1)/3$，$p$ 为足够大的素数 | $F_2=4$，跳过根，漏过 | $a=2^w$，主幂通过 | 阶介于 $p$ 和 $2p$，立方门槛失败，任意合法共享树的幂次数无界 |

每行均可针对预先指定的正轮模数 $m$ 和长度下界选取，同时避开原来的轮筛及稀疏筛。本文的“门槛失败”指 $n\ge e^3$，其中 $e$ 为算法返回的实际阶。它仅足以拒绝该次候选。若程序先测互素性或提前结束，指令顺序和费用均可能改变。

### 固定阶的 gcd 反例

[ShortWord.lean](../BitRace/Replay/Composite/ShortWord.lean) 的 `square_excluded` 表明，旧族 $n=a^2-1$ 在 $b\ge13$ 时已经超出字域。反过来，$a^3\le n+1$ 且 $a>0$ 即保证能选到该底数。

`cubes` 将 $m=3^r d$ 中所有 3 因子去掉，取 $a=2d^6(9(2^{b_0}+1)+1)$，于是 $a\equiv2\pmod9$、$d\mid a$。`Cube.facts` 给出 $n=a^3-1$ 与轮模数互素，$n\equiv7\pmod8$。外给 $F=n-1$ 时商为 1，所有判别式进位都漏过，$F\equiv6\pmod9$。因此
$$a^F\equiv1,\qquad a^{F/3}\equiv a^2\not\equiv1\pmod n.$$
真因子 $a-1$ 同时整除 $n$ 与 $a^{F/3}-1$。`Cube.order`、`cube_strip` 却给出真实剥除只保留 3。不能由固定参数的对照路径推断可变阶算法真正执行了最后一次 gcd。

### 同输入的最长开方和共享幂

[Twelve.lean](../BitRace/Replay/Composite/Twelve.lean) 和 [JointPath.lean](../BitRace/Replay/Composite/JointPath.lean) 的构造如下。写 $m=2^k l$，$l$ 为奇数，取 $d=3l-2$，$X=2^j$，让 $j$ 是 $\varphi(3l)$ 的充分大倍数，保证 $X\ge32d$ 且 $j\ge k$。令
$$t=2X+d,\quad a=tX^3,\quad n=(a^2+1)(a^3+1).$$
因 $X\equiv1\pmod{3l}$，有 $3l\mid t$、$m\mid a$，从而 $n\equiv1\pmod m$。二幂因子、商和用于判别式的参数为
$$F_2=X^6,\qquad u=t^2(a^3+a+1)=F_2P+s,$$
$$P=t^5X^3+8,\qquad s=t^2+(12X^2d+6Xd^2+d^3)X^3.$$
$s$ 奇且 $1\le s\le F_2$，$4P\le s^2$。因 $3\mid t$ 且 $X^6\equiv1\pmod3$，有 $P\equiv2,s\equiv1$，故 $s^2-4P\equiv2\pmod3$，不可能是平方。旧机器确实走完整个根循环。`together_high` 还给出任意预设 $h$ 都可使 $2^h\mid n-1$。这指向另一项可选优化，即在根前积累模 3 的平方剩余测试。本轮未把该优化接入算术控制表。

$a^2+1\mid a^6+1$，$a^3+1\mid a^6-1$，所以 $a^{12}\equiv1\pmod n$。指数 4 和 6 均不成立，得精确阶 12。因 $6\mid a$，有 $12\mid n-1$，主幂通过。正是在这同一个输入上，`longest_pass` 给出每个证书 $c$ 的核验费用
$$A+2+(12t_K+7)(36H+2)+T(c),\quad t_K=\lceil b/(2K)\rceil,\quad H=2Kt_K,\quad A=b+27H+1.$$
这里 $T(c)$ 仍是这台实际后端的重放树时间。若后端不读取该字、改变抽样或提前剪枝，不能从数学可达性直接收取整条模幂链的费。

### 交替位合数和末字

[Alternating.lean](../BitRace/Replay/Composite/Alternating.lean) 中 $R_0=0,R_{j+1}=4R_j+1$。$3R_j=(2^j-1)(2^j+1)$，当 $j\ge3$ 时两因子均小于 $R_j$，故 $R_j$ 合成。[Repunit.lean](../BitRace/Replay/Composite/Repunit.lean) 的 `avoid` 选取任意大的素数 $p\equiv1\pmod{\varphi(3l)}$，从而 $R_p\equiv1\pmod l$。又有 $R_p\equiv5\pmod{16}$。费马小定理给出 $2p\mid R_p-1$，且 $2^{2p}\equiv1\pmod{R_p}$。故所有 2 的幂作底数时主幂均通过。

取 $a=2^w$。原字域末字 $i=2^w-1$ 与整体平移到 $2^w+i$ 后的首字选到同一底数。`high_order` 证明 $1<a^2<R_p$，阶整除 $2p$ 又不整除 2，所以阶至少为 $p$。$p\ge16$ 时 $(2p)^3\le2^p<R_p$。这个家族能绕过任意固定上限的小阶测试，不能据此断言它能绕过独立的强伪素数测试。

## 真实算法与固定加性常数

- [StripPath.lean](../tools/e3/StripPath.lean) 的 `stripped_order` 适用于 $n>1$、整张认证表和通过的主幂。归纳保持已选积整除真实阶，真实阶又整除已选积与余表乘积的乘积。若删去 $q$ 后不再消去，$q$ 必须整除当前阶的剩余部分。结论不需要 $n$ 为素数。
- [SharedPath.lean](../tools/e3/SharedPath.lean) 的 `minimum` 证明共享递归的返回指数整除每个消去指数。左子树返回 $e_L$ 后，右子树的输入为 $a^{e_L}$，所以对任意消去指数 $j$，右子树返回值整除 $j/e_L$。结合已有消去等式，`shared_order` 给出 $v.ok=\mathrm{true}$ 且 $v.e=\operatorname{ord}_n(a)$。允许合数与重复因子。
- `slow_shared` 用 $2^{b_0+2h+2}\mid n-1$ 迫使完整认证表至少含 $b_0+2h+2$ 个 2，故表长至少 $b_0+2h+2$。平衡树的根右半表至少含一半的项，初次取右子积幂的模乘数已经不小于右半表长。任意排列都能迫使至少 $h$ 次模乘。该结论只针对按表长平分的 `Shared.plan`。
- [LastWord.lean](../tools/e3/LastWord.lean) 的 `last_shared` 使用 $p\le v.e\le2^{v.powers}$。对末字族，无须平衡性，任意有效整棵因子树都有同一无界结论。
- [SlackPath.lean](../tools/e3/SlackPath.lean) 的 `slack_exact` 对接 [R0103 的 Handoff.E3](FixedSlack.md)。给定固定 $K\ge13764$、常数 $C$，等价的剩余义务是从某个 $b_0\ge2K$ 起，对每个漏过的奇合数及后端完整叶 $z$ 有 $A+C_9+\operatorname{ticks}(z)+|z|+3\le V(b)+C$。长度超预算时取预算长截断，读证书本身就会违反上界。基于这条等价式，`no_full_width`、`no_fixed_scan` 和 `last_barrier` 分别排除每次写满 $b$ 位的完整二进制主幂，以及每次至少 $b^2/M$ 步的两条共享幂路径。$M>0$ 必须固定。后两条结论要求同一实际后端存在相应的有偿证书路径。未断言一般模乘都满足这个下界。

## 已实现的两项剪枝

1. [Prefix.lean](../BitRace/Replay/Composite/Prefix.lean) 的新调度先读短字最高位，连续 $d$ 个零就拒绝本次尝试。否则遇首个 1 后交给按剩余位数索引的真实后端。没有重排旧证书的免费假设。对 $b\ge24d$ 和 $a^3\le n+1$，$i=a-1<2^{w-d}$。原立方族与阶 12 族的这些字均会截断。`cut` 和 `fast` 对任意后缀给出总时间 $A+C_9+d+3<V(b)$，还要求 $K\ge13764,b\ge2K$，输入先通过两道前筛。`rescued` 在走满开方的同一路径上实例化。每个被截断的证书都只拒绝该次尝试，没有证明其中的整数一定合成。
2. 在 `Screen.join (Dyadic.guard m) Alternating.filter` 中，七个状态识别尾串 $(01)^k$，$k\ge2$。保留 5，拒绝全部 $R_p$ 目标族。与原筛共享逐位读入，`fast` 给普通版精确总费 $2b+2$，`dyadic_fast` 给已补帧版本 $A+3$，均不消费证书。

`Prefix.lost` 证明在 $d\le w$ 时恰好丢掉 $2^{w-d}$ 个完整字，占比 $2^{-d}$。例如 $d=5$ 时是 1/32。这是丢弃候选的比例，实际减少的成功质量至多为它。若每个存活分支的收益至少为 $D$，则 `Prefix.credit` 给出这段选择树的收益下界 $D-4+(3-D)/2^d$。尚须从实际程序证明存活分支、正收益和 E2。末字全 1 能通过此高位门，故还需整数侧筛选。

## 云端核验与复现

本地分支 `研究版`。云端独立盘目录 `${WORKDIR}`。Git 输入归档 `e3-stage3.tar` 来自 `R0204`，将换行统一为 LF 后，12 个文件逐个与运行副本核对一致。沿用锁定的 Lean 4.36.0 和原 Mathlib。无须导入其他分支即可运行六个新主模块的 [short.sh](../tools/e3/short.sh)，不设置 `E3_OVERLAY` 时跳过四个交叉入口。

交叉入口在独立的 `overlay3` 编译视图中合并依赖。底层是[上一轮的联合视图](E3-machine.md)，补入六个新主模块的编译结果。依赖文件来自 `git archive` 导出的下列归档。新模块按列出顺序在视图内用 `lean -o 路径.olean 路径.lean` 生成，`LEAN_PATH` 按视图根、主库编译目录、原 Mathlib 排列。没有在 E0a 工作树内写文件。

- `e3-joint487.tar` 为 E0a `R0188` 的 Decision 依赖闭包，含重复因子。经 Git 比对到 `R0097` 未变。
- `e3-4aa.tar` 为协作方 `R0103` 的新增模块，编译顺序为 `BitRace/Replay/Segments`、`BitRace/Replay/FallbackCode`、`BitRace/Replay/FallbackFuel`、`BitRace/Replay/FallbackPair`、`BitRace/Replay/FallbackBounds`、`BitRace/Replay/FallbackCompare`、`BitRace/Replay/FallbackFrame`、`BitRace/Replay/FallbackTagged`、`BitRace/Replay/FallbackExample`、`BitRace/Generator`、`BitRace/Replay/Buffer`、`BitRace/Replay/BufferFuel`、`BitRace/Replay/BufferPair`、`BitRace/Replay/BufferSavings`、`BitRace/Replay/BufferBound`、`BitRace/Replay/Pumping`、`BitRace/Replay/Flat`、`BitRace/Replay/Shortcut`、`BitRace/Replay/StackFuel`、`BitRace/Replay/StackSaving`、`BitRace/Replay/Live`、`BitRace/Replay/VerifierFuel`、`BitRace/Replay/VerifierSaving`、`BitRace/Replay/SharpCM`、`BitRace/Budget`、`BitRace/Handoff`。
- `e3-shared.tar` 为 E0a `R0097` 的 `BitRace/EF/Criterion` 下 `Shared`、`SharedTest`、`SharedBudget`、`Balanced`。

最终日志 `logs/phase3/phase3-final.log` 和 `logs/phase3/short.zicHcLW3` 对应 197 项构建、6 个主模块和 4 个联合模块的严格编译与内核重放。41 项公理检查通过，仅允许 `propext`、`Classical.choice`、`Quot.sound`。完整退出码为 0。检查点 `checkpoints/phase3/final` 共 93 条，SHA-256 为 `原校验值已省略`。上一轮检查点也已复核。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_NUM_THREADS=4
sha256sum --quiet -c checkpoints/phase3/final
sha256sum --quiet -c logs/phase3/short.zicHcLW3/SHA256SUMS
E3_OVERLAY="$PWD/overlay3" E3_LAKE_FILE=offline.toml E3_LOG_DIR=logs/phase3 bash tools/e3/short.sh
python3 -IB tools/e3/short.py
```

[short.py](../tools/e3/short.py) 用云端已有的 `factor` 对有限回归样例分解，复核因子积，不将其算作冻结机的操作或素性证明。覆盖 65,536 以下全部奇数的交替形状、1 至 10 位字的所有前缀长度、4 个立方族样例、7 个阶 12 样例和 6 个交替位素指数样例。对其中 7 组完整因子表各跑 18 次排序或固定种子洗牌，重复项可能产生相同次序。126 位阶 12 例的幂内模乘次数在 57 至 707 之间。这里没有计合并乘法、制表、认证和搬运。完整输出只留在 `logs/phase3/regression`。
