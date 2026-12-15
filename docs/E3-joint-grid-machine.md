# E3 第三十六轮 · 公共曲线实例、提前分解和资源上限

L-prime-certificates-faster-uniform-bit-race，源码 R0175，分支 研究版。见[数学证明](E3-joint-grid.md)。所有样例在云端执行。测量的是脚本调用与进程高水位，不能换算成冻结指令步数。

## 一、端点反例和立方恢复

[joint_data.py](../tools/e3/joint_data.py) 写 35 个仅含十进制 n 的输入。第一批 j 为 200 和 400，指数百分数 d 取 31、35、40、45、49，$k=2^{dj/100}+2d$，$\ell$ 由 $\lfloor P/k^2\rfloor$ 右移 2 或 4 位再调到奇数。第二批 j=200、400、600，k 换为 $7\cdot2^{dj/100}/6$ 取整加 3d 再向上取偶，右移 $j/100$ 位。然后
$r=\lfloor3P^{3/2}/(8k^2\ell)\rfloor,\ s=1+P\ell-r$。均满足 $(2n)^2\le P^{13}$、$r^2\ge P$、$k^2\ell\le P$，$k^2r\ell$ 接近 $3P^{3/2}/8$。第一批靠近 $k^2\ell=P$ 的常数倍，第二批的进位绝对值随 j 无界。没有声称它们通过两个负号。

[joint_carry.py](../tools/e3/joint_carry.py) 不导入样例参数。取首位 $\theta$，试 $h=-1,0,\ldots,j$，令 $a=\theta-hP$。若 $a<0$，取 $z=\lfloor\sqrt{-a}\rfloor$，试 $r=z+1,z+2$。因为当 $k+\ell\le3r-4$ 时 $(r-2)^2\le-a<r^2$，两次必覆盖。其余情况仍可尝试，失败无判定意义。令 $b=a+r(r-1)=k+\ell$，代 $\ell=b-k$，得三次式

$$(1+P(1+Px)r)(1+P(1+Px)(1+P(b-x)-r))-n.$$

首项 $-P^5r$，每次至多 3 根。所有解逐项检查。35 组在没有长幂的情况下各找到一组真实分解。最大提升 577，最多实际试 884 个三次式。脚本内累计约 0.1154 秒，进程峰值 25600 KiB。没有一个被 25 或 121 截住，旧第一位全不符，其中十组单独满足原次位中半区。首位提升总数至多 j+2，最坏至多 $6(j+2)$ 个根位置，不能当作常数次格归约。对第二批随 j 增长的族，最终会超出这个直接循环。

[joint_audit.py](../tools/e3/joint_audit.py) 在事后独立读取构造和恢复结果，核对每个因子、原乘积、进位、区域和窗口。两组 1160 位及旧 771、444、910、1104、1158 位相关脚本均从上轮检查点复跑，逐字节对照通过。

## 二、一次只得到一个公共关系的真实路径

[joint_probe.py](../tools/e3/joint_probe.py) 仅给出公开输入编号和窗口，未取构造答案。以整数三角消元缩小系数，FLINT 0.8.0 用近似 Gram 选向量。每个合格行均去掉权重并以整数反代核验其属于原格，精确检查一范数。行数是这组约化基满足门槛的行数，不等于所有可能的短向量数。全量枚举可能有指数多个，不计为固定维自动廉价。

| 输入编号 | 公开下端 a | 维数 | LLL 秒 | 峰值 KiB | 合格行 |
|---:|---:|---:|---:|---:|---:|
|0|62|125|全进程经过 1512 秒后停止|119388|未取得|
|0|62|22|5.467|30720|1|
|2|70|22|5.472|30720|0|
|4|80|36|55.650|46080|0|
|6|90|33|46.543|45056|0|
|8|98|33|50.684|46080|0|

这些是按给定窗的单项测量。完整搜索需遍历所有窗，没有把真实 k 所在窗当作已知的免费消息。另一个 57 维尝试按 240 秒上限退出，未返回向量。125 维按进程、参数和工作目录核实后仅停止本轮启动的进程。没有合格行不证明格中不存在合格向量。没有虚报这些试验的高度或结式。

**公共关系复查。** [joint_extra.py](../tools/e3/joint_extra.py) 对编号 0 重建 22 维格，约化 4.349 秒，峰值 30720 KiB。唯一合格行的精确高度有 783 位，完整值见云端 checkpoints/component-0-62-10-1-3.json。该行双次数 (5,1)，分成 (1,0) 与 (4,1)。垂直分量无合格整数根。只有一行，不能做两行非零结式。将 (4,1) 分量拉回得到 $E^2$ 乘不可约 (4,2) 分量。它实际证实清分母损失能达到 2，不能按 y 次数 1 截断。本例只证明这次约化输出缺独立方程，没有证明所有短向量都被同一曲线整除。

**第二次恢复。** 非垂直关系恰有 $Q=a_0+a_1x+x^2J(x,y)$。故 $k\mid a_0,\ k^2\mid a_0+a_1 k$。令 $M=|a_0|,\ g=(M,a_1)$。本例 M 有 500 位，$g=3,\ (M,C)=(M,a_1/g)=1$。令

$$z=-P^{-1}\bmod C^5,\quad w=-(a_0/g)(a_1/g)^{-1}\bmod M^4.$$

则 $e\mid k-z$，$k^2\mid g(k-w)$。[JointAgain](../tools/e3/JointAgain.lean) 的 second、secondPower 已核验。这里不强行约去 g。对次数 22 的多项式，两个平移中心泰勒系数分别要求 $C^{(5-i)_+}$、$M^{(4-2i)_+}$ 整除。两模互素使 CRT 三角指标相乘。取 $U=2^{63}$，行列式为 $C^{15}M^6 U^{253}$。在真实点 $e^5 k^4\mid g^4 Q_2(k)$，因 $(e,k)=1$。使用统一损失 $g^4$，次数 i≥2 时可直接用 $(g(k-w))^2$。实际脚本亦验了 LLL 存在不等式。

[joint_recover.py](../tools/e3/joint_recover.py) 只读取 n 和该公共关系及其公开窗口。23 维约化 0.4665 秒，峰值 25600 KiB。22 条向量达到高度，最小一范数 1542 位。首条根集合以 E0a 隔离根和 FLINT 两法核对，只有一个整数根。短商给非平凡因子。其精确短表示如下。

$$P=2^{200},\quad k=4611686018427387966,\quad\ell=18889465931478580346881,$$
$$r=1901475900342344102244954144768,\quad s=1+P\ell-r,\quad
(f,g')=(1+P(1+Pk)r,\ 1+P(1+Pk)s).$$

原数 1299 位。该路径上完整长幂为零。该子判据依赖关系的零点重数与互素条件，不能外推给任意公共曲线。若 t 的两位任意而首位进位更大，仍应使用正文的曲线投影或标为未覆盖。

## 三、回到冻结费用

- 确定性早拒不消耗随机位。实际总费包含输入、形状、选窗、已访问的全部格、根隔离、必要的重乘和停机。固定维纸笔方案可先选短商及有限小提升；若用随 j 线性增长的 35 例循环，不能用固定次仿射批处理得出任意小二次主项。对固定窗和固定维，精确格、投影和结式的常数尚未接入 Code。
- 恢复 $e=1+Pk<P^2$ 后沿用 LiftK.smallPrime、reduced。先验 $z^{P/2}=-1\bmod e$，再验 $V=A^{P/2},V^e=-1,V\ne-1\bmod n$。由同一素因子可见性处理重数，完整排除 $1\bmod Pe$ 的分解后判素。若 e 认证失败或候选遗漏，只能回退。未预设新合数能产生正证书。
- 取 $f=C/e$，固定小底的两次生成投影平方数为 $\operatorname{size}(k)+\operatorname{size}(f)-2$。核验最迟做 $2(j-1)+\operatorname{size}(e)-1$ 次平方和 $\operatorname{popcount}(e)-1$ 次变底乘。随机底另加两次投影的非首位 1 数。在 e、n 都素且终检可过时，独立均匀单位成功率 $(e-1)/(4e)$，原始字另乘两项范围概率。分支期望仍按[第 35 轮](E3-lift-machine.md)的实际失败叶计费，候选选择和恢复另计。
- 1158 位正例复验仍为固定底生成含自检 1359 次全宽乘积、独立验证最迟 589 次。按已装甲栈的 1360 位字段，输出尾程序首停 2722 步。独立读取需 1360 次读和一次尾检，保存每位各一次压栈另计。截断、错误、超长字段的拒绝不抵消恢复费。上一轮两组 1160 位逐位前端仍分别为 976466580 和 1982414220 步到验证拒绝。它们不属于新输入路径。
- 新 1299 位格和三次恢复尚无两栈装载、弹栈、后继及首停的完整时钟。旧每次乘法都恢复整帧的排程仍遇到三次主项。当前格实验的墙钟不能作为 U、V 或 Miller 比较的证明。

## 四、重放记录

云端 ${WORKDIR}。五模块严格编译并逐一 leanchecker 重放，14 项公理清单通过。最终重放 logs/joint.aoXKUlAn。e3-src36.tar 的 SHA256 为 原校验值已省略。100 项 checkpoints/verified 摘要为 原校验值已省略。完整数据与日志保留在数据盘。旧轮验证使用原始脚本和检查点。以下重跑尽量复用既有结果，不覆盖耗时记录。

```bash
cd ${WORKDIR}
export TEMP=$PWD/tmp TMP=$PWD/tmp TMPDIR=$PWD/tmp XDG_STATE_HOME=$PWD/state XDG_CACHE_HOME=$PWD/cache
set -euo pipefail
cd work36
p=${WORKDIR}/rootfs/opt
export PATH=$p/lean/bin:$PATH LEAN_NUM_THREADS=2
# 请根据本地依赖设置 PYTHONPATH
# 请根据本地依赖设置 PYTHONPATH
# 请根据本地依赖设置 PYTHONPATH
nice -n 10 bash tools/e3/joint.sh ../work35/logs/lift.build/lib
set -o pipefail
sha256sum e3-src36.tar
for f in $(tar tf e3-src36.tar|grep -v '/$');do tar xfO e3-src36.tar "$f"|cmp - "$f";case "$f" in *.lean) cmp "$f" logs/joint.aoXKUlAn/"$f";;esac;done
(cd logs/joint.aoXKUlAn;sha256sum --quiet -c SHA256SUMS)
python3 -B tools/e3/joint_data.py
python3 -B tools/e3/joint_carry.py |cmp - logs/carry
python3 -B tools/e3/joint_audit.py |cmp - logs/check
python3 -B tools/e3/joint_extra.py 0 62 10 1 3 |cmp - logs/component
sha256sum --quiet -c checkpoints/verified
```

新建独立复验工作目录时保留相同相对路径和依赖。生成输入后在新目录运行以下命令，可复核从空检查点开始的两级恢复。不要在原目录覆盖已核验产物。

```bash
python3 -B tools/e3/joint_data.py
python3 -B tools/e3/joint_carry.py
python3 -B tools/e3/joint_extra.py 0 62 10 1 3
python3 -B tools/e3/joint_recover.py
python3 -B tools/e3/joint_audit.py
```
