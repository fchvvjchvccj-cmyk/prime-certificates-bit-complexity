# E3 第四十二轮 · 费用、证据和续算

2026-12-15，L-prime-certificates-faster-uniform-bit-race。工作树 ./，分支 研究版，基线 R0176，核心 R0177，补测 R0178。

## 1. 单位置和两种调度

设剩余标签乘积为 R，标签数 k。对根算 $D_{K/(4R)}$，每个内点将父迹分别复合另一侧子积。复合律在任意交换环成立，叶子恰是各降阶值。取最小标签叶再复合自己得顶层，整个位置共享这一次顶验。每次非零后从待办表删除，整积为零立即失败。可先选使已知模数过界的高重数子集，或在前缀完成后重做对应 Clear；未重验不得沿用较大模数的排除。程序固定全收集，避免改变概率事件。没有根据一次 $D_m=2$ 擅自按周期缩指数。

对一条复合指数 $d=2^a l$，l 奇，若 $l>1$ 令 w 是 l 位长，否则 w 为零。二进相邻迹对首项一次平方，余位各一次平方与一次乘，最后 a 次平方。平方数 $w+a$，乘数 $\max(0,w-1)$。实际指数表为根指数、每个非根结点的标签积各一次、终检标签一次，共 $2k$ 条，统计位长含 1。建树另有 $k-1$ 次普通整数乘。第 h 层的标签积位长和至多 $\log_2R+2^h$，按个数平衡时总宽运算 $O(b+\log R\log(k+1))$，另计每次合乘。按位长或重数收益切半可压低实际加权深度，但必须按实际树形计费，不能继承个数平衡的深度保证。若每层分别重建，最坏位置仍有全部标签。DFS 在深度 h 上需 h 份父迹与常数个相邻对，指数树总位 $O(\log R\,(1+h)+k)$。当前 Python 还保留 k 个叶值；流式实现可先保存终检分支，余叶只累计乘积和已完成标记。

用两栈连续定宽记录，取回再还原相距 l 位的记录至少要移动遮挡的 l 位，一次逐位转栈再返回按每位两步每向计 $4l$，另付读写与状态。可把待办表、指数树、迹栈放在 $W=O((h+k+1)b)$ 位内，朴素每次宽运算定位加常数整趟 $O(W)$，取出两个相邻操作数后普通移位乘除另需 $O(b^2)$。未把上述定位估算冒充编译后的步数。每位置最多两次 Jacobi，取字、比较长度、进位、GCD、建树和预排除都收费。恶意超长流只需读到首个多余位。通过末叶才失败的路径每个位置全付，$t$ 个位置的保守上界是预处理费加 t 倍完整单位置费。任意固定 t 给常数成功概率，$t=\lfloor b/32\rfloor$ 给条件指数质量。

[Clock](E3-clock.md) 的左侧用常数预付 A 和实际核心期望 X。若每个扫描位置成本界为 S，完整树含终验和搬运上界为 T，固定代价为 D，素标签端可把 $A+D+(4(3-\ln2)+o(1))S+(2.293+o(1))T$ 与 $0.4b^2 q_*$ 比较，$q_*$ 可取 $1-2^{-b/256}$ 仅限已有承诺的素数。直接全宽位乘的长链预算仍三次，恶意证书还可有线性个位置。[Timing.Nonprimes](../BitRace/Replay/Timing.lean) 对全部足够长非素 n 和任意预算内 c 均要首次停机严格早于 CM.V。仍缺统一核心、所有素数覆盖、时间截断接续及格和全部搬运的机器证明。早期真因子来自试除、预排除命中、非单位 GCD 或有符号短商。其他失败只能拒此证书。

## 2. 云端结果

[JointRoot](../tools/e3/JointRoot.lean)、[JointOrder](../tools/e3/JointOrder.lean)、[JointGate](../tools/e3/JointGate.lean)、[JointCases](../tools/e3/JointCases.lean)、[JointAlgebra](../tools/e3/JointAlgebra.lean)、[JointCount](../tools/e3/JointCount.lean)、[JointMax](../tools/e3/JointMax.lean) 在 Lean 4.36.0 严格编译，leanchecker 重放，29 条公理审计仅用标准三项的子集。主要是共同素因子、局部阶、联合判素、实例、碰撞、包络的整除步骤、换根标量、余量等式。没有把连续几何、一般格算法、代码的全部控制流或概率界标为 Lean 已证。

[joint_test](../tools/e3/joint_test.py) 对 614 个混合位置模式、重复素因子、局部域阶和三种树重算。保留 617、5459、253、18871 和三个旧大例。一次旧脚本把 M=1 的 31 当成可用输入，现按定义排除。第一次混合格试样与载体不互素，已改成 CRT 生成并加互素检查。原试样生成时可能取到介于 b 和 6j 的素数，导致一例未被 lcm 吸收，已修正该样并重建全部 12 例逐整数比对。用于选样的伪素筛均另行认证。默认启用 [精确约化](../tools/e3/joint.py) 后备，FLINT 发现行须精确满足列权、整除、非零和严格一范数。失败时按有理 Gram–Schmidt、最近整数和 3/4 Lovász 条件继续。每次交换使正整数前缀 Gram 行列式乘积按至多 3/4 收缩，故终止。强制关闭浮点时在 516 位矩阵元的五维例捕获真因子。[probe.py](../tools/e3/probe.py) 也接入。原生库进程崩溃、资源耗尽不在数学算法的返回保证内。

[joint_scale](../tools/e3/joint_scale.py) 生成四类。每组三个尺度按 128、192、256 排列，分别为全平滑、单 p、需第二阶段的单 p、重复 p。全平滑组只有 3 至 41 间的 12 个不同奇素因子，无一个满足旧方向。各组 M 都不余正负一。下表最后一列是**仅逐标签降阶**重复长链的平方加乘，不含其顶层。联合列已含树和顶层，另各有 12 次合乘，不计 Jacobi。完整账见云端 logs/cost 和 logs/test。

|j、类别|n 位|u 位|位置、长迹|共享平方、乘|逐标签|
|---|---:|---:|---|---|---:|
|128 平滑|750|—|2,2|1640,1360|19052|
|128 单|751|64|3,2|1641,1361|19092|
|128 二段|754|65|2,2|1644,1366|17805|
|128 重|750|65|8,2|1635,1357|17685|
|192 平滑|1137|—|8,2|2410,2004|26917|
|192 单|1139|100|2,2|2413,2007|26969|
|192 二段|1136|98|17,3|3550,2948|33136|
|192 重|1138|99|4,2|2411,2005|26939|
|256 平滑|1521|—|12,2|3179,2645|36077|
|256 单|1519|133|13,2|3178,2642|38792|
|256 二段|1520|133|26,5|7736,6432|47171|
|256 重|1518|128|6,2|3172,2638|35995|

单字输出本身只需取 b 位和封口。若先验证候选再自验，同字两次代数费逐项为上表两倍，外验一次。若仅生成后自验一次则只付一遍。复现样例刻意筛选至少两个成功位置，不能估计总体均值。256 二段样例的完整树加合乘共 14180 次，含重复自验 28360 次，外验 14180 次。另有 244 位 $8\cdot3^{150}\cdot5+1$ 用全零字通过。合数负控六例分别为 $2^j3^{50}+1$、$2^j3^{52}-1$，均真正执行长迹后失败，不能替代最坏时间。另有 288 位 $4\cdot3^{85}(35\cdot11^{42})+1$，标签 3 和未知块、下界 5，字 3 通过；拒重叠和虚报 6。两块格另得真因子 7415756011335141998755713751449601。

[joint_find](../tools/e3/joint_find.py) 在完整 M 上用 H=b，固定 $d_0=1$，无层号或目标输入。旧 $d=1$ 首层在九组给定前缀均未获目标；直接枚举正乘子需走到对应 64 至 133 位的 u。平滑指数的单 p 及重 p 各用 (5,1,2) 与 (8,8,3) 个原字位置。三组二段例单靠平滑指数在 (23,35,47) 次全部未中，公开 U=2b 后分别在 (3,7,3) 次取得，实际批次 (1253,5665,2529)，余阶 (769,1153,1543)。其中 192 例多项式乘 402215 次、首一余式 277585 次，不能从七次长链推断整体低价。原型只对尺寸适用的纯幂底数试 80 个迹作独立认证，普遍保证须用正文的一元恢复或完整素性认证。小模数上 M=77,Y=28,U=25 得整环后可拆 7、11。旧大例完整重数后短商零格，原公开格对本表输入不适用。没有据此给跨输入加速比，未重跑 641 或 798 维。

## 3. 复验记录

目录 ${WORKDIR}。旧 work41/checkpoints/verified 共 147 项，摘要 原校验值已省略。本轮 checkpoints/verified 共 367 项，摘要 原校验值已省略。旧 160 和 96 份证书重放见 logs/old、prev、prior。新证书及结果只在数据盘。部分早期分区超时或碰到深度上限，混用两套权重也导致过共享顶点不一致，均未用作通过证据。最终按完整根片验证。检查点原子写入，已有片跳过；未完成的探索子片不在最终清单。

~~~bash
cd ${WORKDIR}
sha256sum --quiet -c checkpoints/verified
(cd ../work41 && sha256sum --quiet -c checkpoints/verified)
~~~

以下在新建同级目录复跑。先上传本轮运行源，沿用旧编译依赖。最初使用较慢的 joint_cover，余片换为 joint_fast。两种发现器证书无需逐字相同。

~~~bash
set -eu
mkdir -p logs tmp state cache lib/tools/e3 checkpoints plus/{tmp,checkpoints} edge/{tmp,checkpoints}
export TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
# 请根据本地依赖设置 PYTHONPATH
cp ../work41/lib/tools/e3/*.olean lib/tools/e3/
bash tools/e3/joint_check.sh
gcc -shared -O3 -fPIC tools/e3/joint_lp.c -o tmp/lp.so
cp tmp/lp.so plus/tmp/
cp tmp/lp.so edge/tmp/
touch plus/narrow
seq 0 95 | xargs -P 10 -n1 timeout 400 python3 -B tools/e3/joint_fast.py
seq 0 95 | xargs -P 8 -n1 timeout 380 python3 -B tools/e3/joint_verify.py > logs/check
(cd plus; seq 0 119 | xargs -P 12 -n1 timeout 320 python3 -B ../tools/e3/joint_plus.py make) >logs/plus-all
(cd plus; seq 0 119 | xargs -P 8 -n1 timeout 260 python3 -B ../tools/e3/joint_plus.py check) >logs/extra
(cd edge; seq 96 167 | xargs -P 10 -n1 timeout 320 python3 -B ../tools/e3/joint_plus.py make)
(cd edge; seq 96 143 | xargs -P 8 -n1 timeout 260 python3 -B ../tools/e3/joint_plus.py check) >logs/edge
(cd edge; seq 144 167 | xargs -P 8 -n1 timeout 260 python3 -B ../tools/e3/joint_plus.py check) >logs/far
python3 -B tools/e3/joint_first.py
for j in 128 192 256; do timeout 330 python3 -B tools/e3/joint_scale.py "$j"; done
for f in stage mix test cost find; do timeout 300 python3 -B tools/e3/joint_$f.py; done
~~~
