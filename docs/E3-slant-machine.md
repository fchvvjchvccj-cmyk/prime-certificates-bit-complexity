# E3 第三十九轮 · 证书和云端复现

2026-12-14。[主证明](E3-slant.md)。本地 研究版，源码 R0210。由 R0211 续作。

## 结论分层

| 层级 | 核验范围 |
|---|---|
| 恒等式和局部理论 | 主证明第 2、3、6 节。双向 Taylor 首项、坐标代数有 Lean 引理。局部 Gauss 可加性、整系数内容、最高行和分支互换的整体证明为纸笔 |
| 渐近投影 | 第 4、5 节。周期格点、饱和性、卷积体积和消元为纸笔。Lean 核验代数主项和若干吸收不等式 |
| 有限尺寸 | 首层新支撑 1381 维只计算精确指标与权重，没有执行这一大格的 LLL。第二层给出尺寸选取原理，没有给出最小统一次数或 j 阈值 |
| 连续覆盖 | 160 份有理证书，独立核对 3639 叶、72780 组三次 Bernstein 系数、1091700 个坐标，严格负余量逐坐标超过 1/4000000。10 个二次单项式的组合系数绝对值均不超过 100。没有用浮点容差 |
| Lean 4.36.0 | 3 个模块严格编译、leanchecker 重放。18 项公开定理仅依赖 propext、Classical.choice、Quot.sound 的子集。没有让 Lean 读取整张证书，也未形式化全部 LLL 和整体算法 |
| 合数回归 | 以下小尺寸新投影和旧样例。没有声称 1299 位输入经新大格端到端执行 |
| 冻结机器 | 无一般双栈 Code、字段处理或最坏费用定理 |

[SlantTaylor](../tools/e3/SlantTaylor.lean) 的 changeIndex 对仿射下标用低阶矩递推，both 同时给正反两式。[SlantCore](../tools/e3/SlantCore.lean) 含整除、局部代换、换根、压力点、面积主项化简、两条件和小段常数。[SlantBound](../tools/e3/SlantBound.lean) 核验两段 κ 界、吸收及最高行标量不等式，域取有理数。实极限的证明见主文。

[搜索器](../tools/e3/slant_cover.py) 在有理单形上解线性规划，选择测试投影。规划仅用于发现非负权重。证明用[独立检查器](../tools/e3/slant_verify.py)重建原不等式、极化、二分树和各个严格余量，完全不调用规划器。最终仅使用 checkpoints/extra-0.json 至 extra-159.json。早期试算有换根偏移符号错误，修正后仅用小根和旧局部约束的一些分片未通过。原试算日志和其他前缀均不作为证明。终版引入两支最高横行的 P 幂和 E 零处消失阶。五块的叶数与最低有理余量见 logs/summary。选择的 z、T、R 及对应分支均写在各证书中，可全取其并集。中断时先校验已完成的分片，再单独生成缺失编号。

[回归](../tools/e3/slant_test.py) 对 1701=3⁵·7，P=4，C=425，真点 (k,r,s,ℓ)=(1,1,4,1)，取新曲线 Z−t+4E²、斜率 5/2、z=4。纵界 2、3、4 的环境维数为 19、36、59，投影秩为 9、13、17。逐一验真点整除、HNF 指标、饱和交格 Gram 行列式、带整数原像的正交投影，合格短行 5、9、13，均从结式找回 k=1。另取 U=R−x 验非对称偏移 β=1、γ=0。旧双正样例 q=2、3、4 两支中各有一支找回 (1,1)，含非均匀 n 赋值。104329、226981 重复因子样例的候选仍有 (1,4)、(1,3)。旧 1299 位输入先得 gcd 33；另跑原方法，20、21 维无短行，22 维得到 k=4611686018427387966 并重乘通过。未把两条路径相加计时。

## 独立盘与检查点

目录 ${WORKDIR}。六份上传源码 SHA-256 与本地工作文件相同。Git 的 LF 规范化可能使末行换行字节不同。最终 checkpoints/verified 有 188 项，SHA-256 为 原校验值已省略。原目录只读复核如下。

~~~bash
cd ${WORKDIR}
sha256sum --quiet -c checkpoints/verified
cat logs/summary logs/reg
~~~

重新计算用独立盘上同级的新空目录，保留旧依赖，只上传本轮六份源文件至 tools/e3。核对挂载和可用资源后执行。完整日志、证书、计算输入和检查点只保留在云端。

~~~bash
set -euo pipefail
mkdir -p tmp cache state logs lib/tools/e3 checkpoints
export TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
p=${WORKDIR}/rootfs/opt
export PATH=$p/lean/bin:$PATH LEAN_PATH=$PWD/lib:$p/mathlib/lib LEAN_NUM_THREADS=2
# 请根据本地依赖设置 PYTHONPATH
for n in SlantCore SlantTaylor SlantBound; do
  lean -DautoImplicit=false -DwarningAsError=true -o lib/tools/e3/$n.olean tools/e3/$n.lean >logs/$n 2>&1
  leanchecker -v tools.e3.$n >logs/$n.replay 2>&1
  echo import tools.e3.$n >>tmp/Audit.lean
done
awk '/^theorem / {print "#print axioms BitRace.Slant." $2}' tools/e3/Slant*.lean >>tmp/Audit.lean
lean -DwarningAsError=true tmp/Audit.lean >logs/audit
seq 0 159 | nice -n 12 xargs -P 16 -n 1 python3 -B tools/e3/slant_cover.py >logs/extra
seq 0 159 | nice -n 12 xargs -P 12 -n 1 python3 -B tools/e3/slant_verify.py >logs/recheck
python3 -B tools/e3/slant_verify.py sum logs/recheck >logs/summary
# 请根据本地依赖设置 PYTHONPATH
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cp ../work37/checkpoints/{0.n,component-0-62-10-1-3.json} checkpoints/
for x in cases project ideal; do
  nice -n 10 python3 -B ../work37/tools/e3/orbit_$x.py >logs/$x
done
python3 -B tools/e3/slant_test.py >logs/reg
sha256sum tools/e3/*.{lean,py} lib/tools/e3/Slant*.olean logs/* checkpoints/* >tmp/new.sha
sha256sum --quiet -c tmp/new.sha
mv tmp/new.sha checkpoints/verified
~~~
