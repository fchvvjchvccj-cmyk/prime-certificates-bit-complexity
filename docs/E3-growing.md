# E3 · 随位长增长的试除表

命名空间 `BitRace.Replay.Composite.DuoStop.Growing`。记 b 为输入 n 的二进制位数。对任意预先指定的正整数 W、M≥131072 和位长下限，构造任意大的奇合数 n。W 可含 2、3 的任意幂。

| 定理 | 能保证不整除 n 的所有整数 d | 前提 |
|---|---|---|
| [unconditional](../tools/e3/GrowLive.lean) | 2 ≤ d ≤ ⌊b/10⌋ | 项目现有 Mathlib |
| [jacobsthal](../tools/e3/GrowLive.lean) | 2 ≤ d ≤ 2^⌊b/20⌋ | 另需 Quadratic |

两者同时满足 n≡1 mod W，最小素因子恰为构造中的 p。每个目标类各有一个原长度的实际标记字，标记数和解码值均与 n 互素，通过五次模乘前筛，所有整除 n−1 的正指数在该底数上都避开 ±1。`Stress.chosen` 适用于由最低块决定的任意 Octant 目标函数，并满足自动三幂提取的余因子门槛。每个固定底数 2 至 1024 都是这个 n 的费马见证。若另加底数 2 的费马测试，后面未执行的投影不能收费。

本轮没有证明 [双雅可比首零族](E3-duo.md) 也有上述增长性质。这里没有规定首个雅可比符号，不能合并两族的费用。保留原字长度的低三位强制改写可先选原本就在目标类的字，实际机器仍须证改写不影响其余轨道。换成更短的抽样字需重新证可达性。

## 如何利用第 021 组

[第 021 组说明](https://github.com/openai/math/blob/main/lean/docs/021.md)包含 Jacobsthal 的二次界及更强的迭代对数节省。这里只需要前者。`Quadratic` 采用其[比较命题](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Jacobsthal.lean)的量词和实常数，`use_bound` 把区间长度上界放宽到自然数 c 乘 k²。[外部工具链](https://github.com/openai/math/blob/main/lean/lean-toolchain)为 Lean 4.34.1。本项目未移植外部证明，没有导入比较模板，也没有添加公理。指数范围的结论是带显式参数的蕴含式。

1. [GrowCRT](../tools/e3/GrowCRT.lean) 先选素数 r>3 且 r≡1 mod (W·1024!)，置 m=r−1。再取足够大的素数 p≡2 mod 3r，尤其 p>1024^(12m)。于是 3r 与 p−1 互素。
2. 设 A=3^(2t)mr，B=p(p−1)。解出 0<u<B，使 Au≡−1 mod p、Au≡m mod (p−1)。考察 n(j)=1+A(u+Bj)。每项都被 p 整除，且在模 p−1 下等于 r。小于 p 的素数若整除 A，则 n(j) 模它为 1。若整除 B，则它整除 p−1，故与 r 互素。
3. [GrowGap](../tools/e3/GrowGap.lean) 令 U 为其余小于 p 的素数之积。AB 模 U 可逆，取 y 满足 yAB≡1+Au mod U。此时 n(j)≡AB(y+j) mod U。只需在 0≤j<L 中找一次 gcd(y+j,U)=1。U 的不同素因子至多 p 个，且 U≤4^p。无条件取 L=4^p 即够。二次界允许 L≤cp²。
4. [GrowTrap](../tools/e3/GrowTrap.lean) 证明 v=mr(u+Bj)<p⁴L。只要 p⁴L≤3^t，便有 n−1=3^(2t)v，v<3^t，n≤3^(3t)。v 含额外三幂时沿用 [DeepHalf](E3-deep-half.md) 的实际提取定理。证明用 p 不需要作为机器输入。
5. [GrowBound](../tools/e3/GrowBound.lean) 用 3^24<2^39 控制舍入。无条件取 t=2p 得 b<10p。二次界下令 l 为 p 的位数，取 t=4l，令 l≥131072+4·size(c)。由 2^25≤3^16 得 p⁴L≤3^t，再由位长界得 2^⌊b/20⌋<p。

## 同一条路径的费用

若选中并通过固定筛后，在 2 到 b²+2 全部落空时实际支付至少 b²+1 步，则任意固定余量都存在超时合数。这里逐个整数收费。只除素数、批量筛选或有其他早退时需另证费用。

`Stress.post` 在任一 Stress 模数和同一选中字上，要求给定通过 Backend.Tests 的后端、真实 HalfPath、实际双轮平方次数 j 满足 root<2^(j+1)，并且目标后继实付不少于该后端。在这些条件下原后端拒绝，目标后继至少花费 15b²，违反 Remaining（c≤b）。只靠试除漏过不能推出后续必走这条排程。LucasBridge 和 LucasCache 的连续段另有价格，不在此定理内。未完成全域 E3 时限。

## 复验

云端 `${WORKDIR}`。沿用 [phase13](E3-duo.md) 的依赖和环境，接续其核验输出运行

```sh
export LEAN_PATH=$PWD/view13/.lake/build/lib/lean:$LEAN_PATH
E3_LOG_DIR=logs/phase14 bash tools/e3/growing.sh logs/phase13/duo.build/lib pair11/lib
```

Lean 4.36.0 三项严格选项编译和 leanchecker 内核重放六个模块，17 项公理审计通过。日志为 `logs/phase14/growing.QVFPMOxC`。

提交 `R0171` 的七份运行文件与云端逐字节一致，e3-final14.tar 的 SHA256 为 `原校验值已省略`，检查点 `checkpoints/phase14/verified` 的 SHA256 为 `原校验值已省略`。在上述云目录核对两轮清单可执行

```sh
sha256sum --quiet -c checkpoints/phase13/verified
sha256sum --quiet -c logs/phase13/duo.1DrX42bV/SHA256SUMS
sha256sum --quiet -c checkpoints/phase14/verified
sha256sum --quiet -c logs/phase14/growing.QVFPMOxC/SHA256SUMS
```
