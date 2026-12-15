# E3 第四十轮 · 复核范围与续算记录

2026-12-14，L-prime-certificates-faster-uniform-bit-race。[双侧结构](E3-signed.md)，[同域迹和联合概率](E3-signed-trace.md)。本地 ./，研究版。接 R0206。核心源码提交 R0207，子格与原像 R0208。沿用已准备的冻结题。

## 1. 结果分层

| 对象 | 已验范围 |
|---|---|
| Lean 4.36.0 | 六模块严格编译、leanchecker 内核重放、30 项定理的依赖为 propext、Classical.choice、Quot.sound 的子集。包括同域阶、带重数继承、符号、两个门版本共用的条件定理、双向恢复和实际通过门的合数 |
| 连续证书 | 第 39 轮原 160 份逐一重放，分组 1951、54、52、425、1157 叶。沿零面分别复用 684、37、13、122、307 叶作新的一维二次外推，不生成新规划结果 |
| 第一层 | 整数支撑及正权组合检查，含行展开封闭。673 为三选一的最大维数。没有全尺度跑完所有大格 |
| 实际短行 | n=517，Π=4，M=129，k=−1，ℓ=1，列权为一。构造 641 维直接格整基，三角指标 $129^{1212}$。完整 LLL 在 540 秒保护时间内没有返回，日志只到整基。改用前 146 行，低三角使后续列全零，实际验 U·B=L、所有行的真点整除。144 条非零行满足一范数严格小于 $3^{16}=43046721$。首条一范数 7014550，47 个非零系数，次数 46，唯一整数根 −1 重数二。独立按下式重验系数。小样不证明通用耗时 |
| 零进位 | j=128，$r=-1,s=2,\Pi=2^{128}$，k 依次为 1、$-(2^{100}+7)$、$2^{190}+41$。514、714、894 位。每例从 n 重建参数，六窗 13 维实际 LLL、精确行列式、变换矩阵、范数、整数根与重乘通过 |
| 第二层 | 37、70、139、226 秩的子区域有限不等式已逐格计数。未完成全域统一尺寸和实际全域约化 |
| 概率与代价 | 纸笔证明。重复素因子公式、素数计数和扫描用独立整数回归。冻结双栈机器、一般输入量词与最坏总费用未证明 |

首条短关系 $Q(x)=\sum c_j x^j$ 恰为纯 x，逐项核验
$$129^{16-i}\mid\sum_{j\ge i}c_j{j\choose i}(-1)^{j-i}4^{48-j},\qquad 0\le i<16.$$
即代 $x=(E-1)/4$，乘 $4^{48}$ 后的低系数整除，足以不信任约化器。$E=-3,\ r=1,s=4$ 给 $(-11)(-47)=517$。脚本使用 FLINT 发现候选，实际验收按整数值，不从浮点约化参数推导 LLL 定理常数。

[回归脚本](../tools/e3/signed_test.py) 含 1701 的重复因子、779、299、两负乘子和大幅抵消。四方向举例 517、1501、819、299。n=19 的字 11001 和短辅助 000 成功，检查缺位、超长、非法符号、尾随、H 越界、错误辅助和退化值。n=5459 的 13 位字 8190 是三道门通过却合成的样例。程序 verify 仅测试门和解码，不能直接作判素器。对 3 至 1499 的 749 个奇 M 枚举全部迹，72 个含重因子的模数仍有解。另查 140 个形状匹配的主素数。模 27 的辅助门恰一根。

同字模拟使用固定种子作可重复回归，每组 2048 个 257 位字，j=64，L=8。实际数值保存在云端 logs/test2，模拟不承担证明。

| ε,τ | 首位置命中 | 最终通过 | 总检查位置 |
|---|---:|---:|---:|
| +,+ | 128 | 818 | 13191 |
| +,− | 122 | 821 | 13256 |
| −,+ | 119 | 841 | 13136 |
| −,− | 137 | 837 | 13121 |

## 2. 云端续算

目录 ${WORKDIR}。上轮检查点 ../work39/checkpoints/verified 的 SHA-256 为 原校验值已省略。本轮 checkpoints/verified 共 37 项，SHA-256 为 原校验值已省略。包含源码、olean、审计、回放、边界外推、实验日志和 checkpoints/short-146.txt 原像。云端输入由本地工作文件上传，Git 末行换行可能规范化。计算数据未回传。

只读复核如下。

~~~bash
cd ${WORKDIR}
sha256sum --quiet -c checkpoints/verified
(cd ../work39 && sha256sum --quiet -c checkpoints/verified)
~~~

复跑时另建同级目录，保留 work39，只把本轮十份源码放入新目录 tools/e3。以下为等价命令，路径与参数不依赖本地计算。旧目录中的 tmp/check.sh 使用相同严格参数，在空日志目录执行。

~~~bash
set -eu
mkdir -p tmp cache state lib/tools/e3 logs checkpoints
export TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
# 请根据本地依赖设置 PYTHONPATH
bash ../work40/tmp/check.sh
python3 -B tools/e3/signed_grid.py search > logs/grid
python3 -uB tools/e3/signed_test.py > logs/test2
python3 -uB tools/e3/signed_large.py 146 > logs/block
w=$PWD
(
  cd ../work39
  export PYTHONPATH=$PWD/tools/e3:$PYTHONPATH
  seq 0 159 | nice -n 12 xargs -P 8 -n 1 python3 -B tools/e3/slant_verify.py > "$w/logs/replay"
  python3 -B tools/e3/slant_verify.py sum "$w/logs/replay"
  seq 0 159 | nice -n 12 xargs -P 8 -n 1 python3 -B "$w/tools/e3/signed_face.py" > "$w/logs/face"
  python3 -B "$w/tools/e3/signed_face.py" sum "$w/logs/face"
)
~~~

本轮完整 641 维试验使用 timeout 540 python3 -uB tools/e3/signed_large.py，未保存全格短基，后续可从确定性整基重建。脚本使用 python-flint 0.8.0。以 checkpoints/verified 为最终有效清单，早期探针、首轮插值的浮点类型错误及搜索日志均不作证明输入。修复方式是让外推零及正负一坐标都为 fmpq，重验全部 160 个编号。

## 3. 仍缺的冻结结论

[Nonprimes](../BitRace/Replay/Timing.lean) 要求同一固定机器对所有充分大位长、每个非素数和每个长度至多 $8(3+b(6(b+2)+20))$ 的证书均有 $M.v(n,c)<CM.V(b)$。正确性本身不限串长。还缺特殊形状之外的覆盖、低命中或缺失辅助门时的可靠回退、全部格及消元的确定性双栈实现和实际常数，尤其是任何未被结构法捕获的合数可能走到最后一次长迹才失败。还需给出字段前缀与尾随处理、所有路径的首次停机、同机生成与验证、随机带消耗、成功输出长度和与素数端拒绝、生成时限的合并证明。单迹可靠性及素数对平均成功率均不能代替这些量词。
