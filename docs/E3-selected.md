# E3 · 只处理选中字时的拒绝路径

[联合入口 joint](../tools/e3/ShortRoute.lean) 位于 `BitRace.Replay.Composite.DuoStop.Growing.Interval`。在 [无条件区间筛](E3-interval.md) 的同一个 n 上，原始宽度给真实运行，其他宽度给算术可达性。标记字随宽度、目标类和单位缩放重新选择。

## 对接 0874438

[SelectedLate](../tools/e3/SelectedLate.lean) 用 E0a 的 `Half.Selected`，仅要求选中且通过前筛的后继运行。K=16384，M≥131072，q=3。选中类 f 由模数最低块决定。

* `same_word` 从同一个 `Late` 证明 Eighth 选中、后端返回 false、五轨入口的实际 Runs。全程使用 `Octant.codec e hk f`，Eighth 只比较选中条件。
* `selected_run` 从复位的 `Frame.ready` 开始，整数带和另一栈均为空。精确费用是 8 + Half.price + B.steps。门禁只执行一次。此处没有插入额外轮筛。若调用旧版 `DeepHalf.run`，固定轮筛那趟往返仍须单独收费。
* `selected_over` 在同一字有真实 Route、实做的双轮平方数 j 满足 root<2^(j+1) 时，给出 B.steps+1=tree.time+j·LucasPair.price。于是 B.steps≥15b²，违反 `Trial.Due` 的 H+Half.price+B.steps+9≤V+c+字宽（c≤b）。逐步平方的证据不能移到任意连续段后端。若先做别的检查并提前退出，未走的平方不计费。

`Selected.Tests` 约束后继结果。它没有强制执行任何特定模幂排程。声称真实超时还需展示 Route 及次数条件。

## 短字核查

标记表达式与主仓 `R0121` 的 `lean/RaceFoldMark.lean` 中 mark w 3 r i 对齐。

    X = 8·(8·(2^w+i)+r)+3
    0 ≤ r < 8，0 ≤ i < 2^w

[ShortWitness](../tools/e3/ShortWitness.lean) 对任意 w≥2 选择 Y 为三幂，使 256≤⌊2^(w+6)/Y⌋<768。选 c 和 c+64，让 cY 与 (c+64)Y 都在标记区间、低六位为 8r+3，且 c+64≤1024。它们与 n 互素。若两者乘同一单位 s 后的 12m 次幂都模 p 为 1，消去共同因子 (Ys)^(12m)，得到两个不相等且小于 p 的整数模 p 同余，矛盾。

`short_route` 取 a=Xs mod n，s 可以是 Montgomery 基数的逆或 1。a 是单位，a^12≠1，因此也不可能在单位字上命中低阶前筛。取 T=root、v=rest，均由 n−1 自动确定。v<T，首投影 y=a^(vT)≠1，回验 y^T≠1，所有中间三幂位置都避开 ±1。只有采用这一顺序且无额外提前出口时，才实际执行到末次回验。

该结论涵盖 970 位及其他正好采用此式的自由字。它没有改变旧 `Dispatch.reached` 对字长的定义，也没有给短字装载、截断、前筛、门禁及换帧的总时间。未把素数成功率推到合数上。

## 有限回归

[short_selected.py](../tools/e3/short_selected.py) 逐个测试 5 至 2999 的奇数、八类和每类四个自由字，用直接总幂核对分段判据。素数上有 136 次通过、8 次首投影退出，合数有 58 次末回验退出，未出现误收。这里没有把某个素数的失败字当成整数合成证据。

另核对 n=2·3^82870+1（131347 位），最小素因子 13043。w 取 2、970、1011、1014 和原实际字固定低三位后的 49253 时，八个 r 都可取 i=0。按真实 R 算出模 13043 的缩放投影与回验，验证低阶和末次不等，同时检查 X 与整个 n 的最大公因数。该例可由试除 13043 排除，并非上述无界族的实例。未进行全长模幂计时。

## 云端复验

根目录 `${WORKDIR}`。从 `R0198` 取 Octant 相关 24 个源码，逐字节对照 E0a 的 octant-snapshot。e3-selected.tar 的 SHA256 为 `原校验值已省略`。将该研究线 checkpoints/f912/lib 的 BitRace 库复制进独立 lib，缺少的旧模块由 view13 补齐。lib/tools/e3 链接到上一轮已验证的区间筛依赖。以下命令使用固定 Lean 4.36.0，保留前轮 Mathlib 和 race 系列依赖路径。

```sh
# 请根据本地依赖设置 LEAN_PATH
E3_LOG_DIR=logs/phase17 bash tools/e3/selected.sh lib ../pair11/lib
python3 -IB tools/e3/short_selected.py
```

日志 `logs/phase17/selected.noeqBlF1`、`logs/phase17/regression`。重新严格编译并重放 OctantLink、HalfTrial 和三个 E3 模块，另有七项公理白名单检查。

本地提交 `R0199` 的五份运行文件与云端逐字节一致。e3-final17.tar 的 SHA256 为 `原校验值已省略`。检查点 `checkpoints/phase17/verified` 的 SHA256 为 `原校验值已省略`。

```sh
sha256sum --quiet -c checkpoints/phase17/verified
sha256sum --quiet -c logs/phase17/selected.noeqBlF1/SHA256SUMS
```
