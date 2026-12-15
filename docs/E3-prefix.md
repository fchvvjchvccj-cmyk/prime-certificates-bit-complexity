# E3 对照记录　按需申请因子能解决什么

**结论**　优先采用 R0088 的请求顺序，搭配 [R0099 的提前判零](E3-zero.md)。这一步能删去最终 gcd，有些合数上还能省主幂。它没有给出所有大奇合数的拒绝时限。首项只要是合法素因子，对一族任意大的合数就存在很长的第一轮模幂。逐次调用全宽二次模乘的实现仍面临超时。

## 两版的假设和交付

| 项目 | R0086 中的 LargeOrder 等价实现 | R0088 的 Prefix |
| --- | --- | --- |
| 判定依据 | 一般阶、阶的素因子和立方门槛、单判别式等，Shared 及 Cluster 共享求幂 | 直接令 e=n−1。保留积 f 的位长超过 ⌈b/2⌉ 即收尾，e 不够长即拒绝 |
| 因子 | 旧共享树在给定整表上求阶 | 只认证保留项。可剥合数，达到门槛后忽略余表，首次剥除后省主幂 |
| 抽样 | scaled_rate 接受合格单射和固定单位缩放 | Implements 指定 OrderSample.base，直接取 2^w+i，无初始投影，未给任意缩放的成功率结论 |
| 成功率 | b≥2048 且满足 Handles 等条件，坏字比例 ≤1/(8b) | b≥131072，逐字合格分解 p−1=u·prod(l)、u≤2^⌊b/256⌋，请求均为素数并通过认证，坏字比例 <1/(2b) |
| 失败后端 | 旧 BatchPath 仅约束所分析的共享算法 | 允许任意表。原版至多一次 gcd，Zero.check 为零次。两版均需另证实际时限 |

可靠性不依赖合格分解。认证成功必须推出素性。**Request.on_composites** 证明对非素 n，Prefix.Implements 等价于每个正确长度字的 B.yes 均为假。证明里可选空表，不表明机器免费知道 n 合成。接口没有规定合数上会请求哪个 q，也没有给出具体生成器。旧实现上的最坏时长不能直接计入新版。

## 相同输入、短字和请求

[Request.lean](../tools/e3/Request.lean) 与 [ReachPrefix.lean](../tools/e3/ReachPrefix.lean) 在 BitRace.Replay.Composite.Request 下。

1. b=n.size，w=1+⌊3b/8⌋。**zeros** 证明全零选择字给出 a=2^w。旧 1+i 的末字结论不适用于此编码。WordScan 装载后未读输入为空，栈为 n.bits.reverse 和 true :: z.reverse。没有额外的缩放或二幂因子提取。若机器直接把 a 当成蒙哥马利数，数学底数可能变了。
2. **family** 取 Spaced.family 的 s=1，对每个固定非零轮模数 m，给出任意大的奇合数 n=R(256,p)，R(x,p)=(x^p−1)/(x−1)。它们通过原 wheel、Sparse、Alternating，自动提取的二幂因子为 256，旧 Dyadic.hit 漏过。新版并未编入这些筛。若另编下文的平方筛，第三项 255n+1=256^p 直接拦截，不能再收取本族的后端费用。
3. 此字主幂为 1，实际阶 k 的立方不超过 n。**retained、low_scan、low_test** 给出任意可靠认证表上的结论。始终有 f | k | e。若保留 q，写 e=k·t，则 k 不整除 e/q，所以 q 不整除 t。由 f·q | e 与 f | k 得 f·q | k。剥除保留整除关系。因此 k²≤n 时绝不进入末次 gcd。这覆盖了重复 q 以及认证失败、非法和截断列表。
4. **prime_cap、first_cost** 令 r=2^(4(p−1))，则 255R(256,p−1)=r²−1，n−1=256R(256,p−1)。每个素因子 q≤r+1，故首指数 j=(n−1)/q≥r−1，b≤2·Binary.calls(j)+3。**full_first** 表明若额外在该合数上给 Covers，所有正确长度字的所有合格排序都发起这种请求。首项为复合数或空表时不作此断言。换用 Zero.run 在初始积 1 时也要先算该请求才会检查新积。
5. **over_budget** 给出可核查的条件下界。固定列宽 J、加性余量 C，若这族足够大的输入在全零字上，每次都对某个首素因子 q 以 J·N≥b 的 N 列实付至少 Binary.calls(j)·16J·N² 步，则有任意大的反例。取 p>2J+C+256 即可使这项至少为 16b²。真实 WordScan.Backend.probe 给出同字附加一位 false 的预算内拒绝证书，耗时加一为 2b+2w+B.work+4，严格大于 CM.V b+C。这里显式假设的是同一路径实际付费。缓存、专用幂、其他前筛、不同请求生成器均须重新检查。

## 逐步回归

[compare.py](../tools/e3/compare.py) 与 R0088 的 tools/prefix_order.py 对照。对 17 至 255 的奇数、全部该宽度字、字母表 {1,2,3,4,5,7} 中任取三项，核对 311040 条记录的指数、认证、gcd 参数和布尔值。以下是算术扫描，未假设请求表由机器实际产生。

- 取 p=19，b=145，w=55，i=0，n−1=256v，v 奇，底数阶为 152。初始 (e,f,c,seen)=(256v,1,1,false)。前五个 2 将 e 依次降至 128v、64v、32v、16v、8v，f=c=1，seen 自首次剥除起为真。后三个 2 各请求 4v，认证通过后 f=2、4、8，c 依次为 d、d²、d³ 模 n，其中 d=a^(4v)−1。第九个 2 在 8 不整除 4v 处拒绝，没有第九次幂。只给八项则在表尽时拒绝。认证器全拒时第六项先算幂再拒绝。
- 同一输入若直接给 1，首项非法。若给 (n−1)/152，则只请求指数 152，剥除后 e 太短，拒绝。这个顺序使用了已知阶，不提供寻找它的廉价算法。
- [561 的三种终点](E3-zero.md) 分离了积归零、seen 和主幂失败。对 19、20、21 这三个底数，不将其费用相加。小例没有使用大素数概率保证。

## 备选平方筛与 E0c 计时

六个模块在 [Composite](../BitRace/Replay/Composite) 的 SquareTest、SquarePass、SquareChain、SquareLoad、SquarePlan、SquareBudget。对固定 c>0、d≥0，若 n>c+2d 且 cn+d²=t²，则 t−d 和 t+d 都在 (0,n) 内，素数 n 不可能整除其乘积。四项依次为 n、6560n+1、255n+1、1679615n+1，覆盖大于 1 的完全平方和底数 3⁸、2⁸、6⁸ 的三族。另由 find_gap.py 找到 x=3^16 及 p≡49 mod 144 的筛外候选，四项目标模 19 为 14、14、18、2，均非平方。这里只测试剩余类，不断言它走到新版慢路径。

对给定满足 Tail 的后继，令 t=⌈b/(2K)⌉+1，H=2Kt。九轨空栈装载与固定筛花 b+27H+1，未拦截才顺序试平方，每个实际执行项 (3t+3)(36H+2) 步，含比较、开方和清理。未命中恢复原数和自动二幂因子，商轨归零，另一栈空。全部未中再付 Pre.passes·(36H+2)，交付含奇商的包。front 为实际发生的这些费用。SquareTest.clock 的整机 v 在命中时为 front+3，未中为 front+2+后继树时间。若 K≥12(59+74(6·表长+19)) 且 b≥4K，则 12(front+3)≤b²，reject 已证命中时任意证书严格小于 V。exact 保留漏筛叶时限义务，prime_credit 扣除 front+1。该栈布局不同于 WordScan，未把这段费用或筛选效果套到新版。

## 复验和续算

E3 本地基线 R0193，判零 R0099，协作版 R0088。两套库分开检查。依赖构建 397 项，主构建 225 项，六个主模块和三个交叉模块均通过严格编译及 leanchecker，10 项公理检查只允许 propext、Classical.choice、Quot.sound。日志在 logs/phase5/compare.y24luA7b、prefix-deps、traces、find_gap。实际核验提交为 R0194。源码包 e3-final5.tar 与核验用的 12 个文件逐一比对相同。20 项检查点 checkpoints/phase5/final 的 SHA-256 为 原校验值已省略，前轮检查点也已复核。

```bash
cd ${WORKDIR}
export TMPDIR="$PWD/tmp" XDG_STATE_HOME="$PWD/state" XDG_CACHE_HOME="$PWD/cache"
p=${WORKDIR}/rootfs/opt
export PATH="$p/lean/bin:$PATH" LEAN_NUM_THREADS=4
sha256sum --quiet -c checkpoints/phase5/final
(cd view5 && lake -f offline.toml build BitRace.PrefixOrder BitRace.Replay.Composite.WideGap)
E3_LOG_DIR=logs/phase5 E3_PREFIX="$PWD/view5/.lake/build/lib/lean" E3_LAKE_FILE=offline.toml bash tools/e3/compare.sh
PYTHONPATH="$PWD/view5/tools" python3 -B tools/e3/compare.py
python3 -IB tools/e3/find_gap.py
```

下一步需要固定一个可执行的请求生成器，把认证和取因子、累积乘法、判零、主幂及搬运的真实次数放到同一轨迹。全宽逐次模乘受上述下界约束。时间证明还需覆盖未命中族，不能由有限样例或布尔等价替代。
