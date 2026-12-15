# E3 第三十八轮 · 复现和验证范围

[主证明](E3-apex.md)。本地源码 R0135，分支 研究版。没有安装软件、修改设置或在本地补算。

## 内核范围

命名空间 BitRace.Apex。三模块严格编译、leanchecker 分别重放，17 项公理审计通过。

- [ApexLow](../tools/e3/ApexLow.lean) 核验有理式 Φ、困难窗、有限余量、无穷远次数两界推出逐项上界的整数部分、加权估值的标量推论。
- [ApexPair](../tools/e3/ApexPair.lean) 核验分子代换、临界点原式和改进后余量。
- [ApexEnd](../tools/e3/ApexEnd.lean) 核验截角总余量、千维一元常数、小根三次投影下界、双形状的非负界、放松点两个配方上界。

未形式化的部分含实际格饱和、LLL、首项不相消、固定次数高度、全部局部赋值、极小式与消元、常数倍小根分流和端点的整数位长付费。全表是独立 Python 有理数验证，并非 Lean 内核读取了表。

## 云端检查点

工作目录 ${WORKDIR}。logs/apex.zbzhYuTp/SHA256SUMS 记录严格编译及重放。checkpoints/verified 共 22 项，SHA256 为 原校验值已省略。表、证书、检查点和日志只在云端保留。

[apex_test.py](../tools/e3/apex_test.py) 对 h 为 8 至 176 的 8 的倍数直接枚举矩形，另逐点计截角和两种首层。对 n=1701=3⁵·7 做 21 维截角 HNF，验行列式及全基求值整除；对第 37 轮三对分支逐项核对换根因子及次数。首层 1455 和 56953 维只算指标，没有运行大格 LLL。

[apex_grid.py](../tools/e3/apex_grid.py) 以整数分子选参数，[apex_check.py](../tools/e3/apex_check.py) 不导入搜索器，重建次数全集、窗口和原式。两份输出见 logs/apex-grid-out 和 logs/apex-check-out。logs/apex-grid 为 10072 行。三种人工曲线各自的两支在 n 处均有正赋值，缩小投影的两个分支中均有一支找回 (1,1)，另一支不能据失败判素。重复因子旧例 104329、226981 仍捕获。第 36 轮人工进位与审计输出逐字节相同。1299 位旧输入先由 gcd 得 33，另行重演旧结构恢复，在 22 维找回 k=4611686018427387966。后续恢复的费用不加给已经退出的前一路。

## 复现

以下在同一数据盘、同一目录结构的独立空工作目录运行，保留前几轮只读依赖，输入源码为上述提交的七个文件。不要覆盖原检查点。设置工作区临时目录和缓存沿用交接指南。脚本路径均为云端路径。

```bash
set -euo pipefail
mkdir -p logs checkpoints lib/tools/e3
p=${WORKDIR}/rootfs/opt
export PATH=$p/lean/bin:$PATH LEAN_NUM_THREADS=2
# 请根据本地依赖设置 PYTHONPATH
# 请根据本地依赖设置 PYTHONPATH
# 请根据本地依赖设置 PYTHONPATH
# 请根据本地依赖设置 PYTHONPATH
# 请根据本地依赖设置 PYTHONPATH
nice -n 10 bash tools/e3/apex.sh ../work37/logs/orbit.build/lib | tee logs/release
(cd ../work36
 python3 -B tools/e3/joint_carry.py | cmp - logs/carry
 python3 -B tools/e3/joint_audit.py | cmp - logs/check)
cp ../work37/checkpoints/{0.n,component-0-62-10-1-3.json} checkpoints/
for x in cases project ideal; do
    python3 -B ../work37/tools/e3/orbit_$x.py | tee logs/$x
done
python3 -B tools/e3/apex_test.py | tee logs/first
for x in grid check; do
    nice -n 10 python3 -B tools/e3/apex_$x.py | tee logs/apex-$x-out
done
```

原目录可只读复核。

```bash
cd ${WORKDIR}
sha256sum --quiet -c checkpoints/verified
(cd logs/apex.zbzhYuTp && sha256sum --quiet -c SHA256SUMS)
```

## 费用

端点证明用固定维但可能极大的格，直接要遍历二次多个位长窗，常数倍首位提升也极大。没有物化整体算法、冻结 Code 或完整最坏时钟。一次小尺寸回归的墙钟不能当作双栈步数。上游长幂仍可能必要，排除只在明确方向和同一因子前提下用于终检。
