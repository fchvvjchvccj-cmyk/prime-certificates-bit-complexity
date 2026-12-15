# 循环卷积的短整数系数

[Lean 入口](../BitRace/HalfRace.lean) · [有限搜索实验](../tools/half_race.py) · [回归](../tools/test_half_race.py)

对素数输入 $n$ 和与它互素的素数辅助模数 $h$，令 $b=\mathrm{size}(n)$，$H=\langle n\bmod h\rangle$，$Q=(\mathbb Z/h\mathbb Z)^\times/H$，$m=|Q|$。上版[位移检查](ShiftRace.md)所需的表可以用 **$m$ 个短有符号整数**表示。

| 商群阶 | 每个独立系数的绝对值位宽 | $b=131072$ 时 | 位移乘积次数上界 |
| --- | ---: | ---: | ---: |
| $m=2^r$，$r\ge1$ | $\lceil b/2\rceil$ | 65536 | 1 |
| 任意 $m$，$b\ge3$ | $\lceil2b/3\rceil$ | 87382 | $m$ 的不同素因子数 |

不含符号位。常数项由其余系数求和取负得到。求和的位宽可能更大，不能据此把整个后端的读写直接减半。复合辅助模数仍可使用上版通用表。

## 同时保留多个轨道

记 $\pi$ 为到 $Q$ 的投影，令

$$
 f(X)=\sum_{u\in(\mathbb Z/h\mathbb Z)^\times} w_{\pi(u)}(X^{[u]}-1),
 \qquad [u]\in[1,h-1].
$$

自动满足 $f(1)=0$ 和 $\sigma_n f=f$。若 $\zeta$ 为特征 $n$ 的代数闭包里一个本原 $h$ 次单位根，$f(\zeta^u)$ 只依赖 $\pi(u)$，又被 Frobenius 固定，因而只有 $n$ 个可能值。

选一组禁用位移 $D\subset Q$ 和要置零的位置 $T\subset Q$，使每对 $x,ax$（$a\in D$）至少有一端落在 $T$。只要 $f$ 在 $T$ 的每个位置都为零，则 $f\,\sigma_a f$ 在全部 $h$ 次单位根处为零，[通过循环卷积检查](../BitRace/Replay/HalfProof.lean)。

若 $B\le n$ 且 $B^m>n^{|T|}$，在 $[0,B)^m$ 中必有两个不同向量在 $T$ 上给出相同取值。相减得到非零的 $w$，各项绝对值小于 $B$。可在[域上计数和坐标证明](../BitRace/Replay/HalfField.lean)中核对。这里保留了零表排除条件。

### 二的正整数次幂

循环群中每个非平凡子群都含唯一的二阶元 $a$。按 $x,ax$ 成对，每对只置零一端。[恰好一半的位置](../BitRace/Replay/HalfPair.lean)已经足够。取 $B=\lfloor\sqrt n\rfloor+1$。

### 任意循环商群

从生成元 $g$ 出发，对 $m$ 的每个不同素因子 $q$，取

$$
 j_q=(m/q)\lfloor q/2\rfloor,\qquad a_q=g^{j_q}.
$$

它仍然有阶 $q$，能拦住原先同一组禁止的余数。又有 $m/3\le j_q\le m/2$。指数区间 $[0,\lceil m/3\rceil)$ 和每次平移都不相交，故只需在区间外置零。[区间证明](../BitRace/Replay/HalfGap.lean)和[基数证明](../BitRace/Replay/HalfThird.lean)给出 $3|T|\le2m$。取 $B=2^{\lceil 2b/3\rceil}$ 即可。[商群提升](../BitRace/Replay/HalfBridge.lean)将其还原成实用模数上的位移。

## 可复验的输出

| $n,h$ | $m$ | 位移指数 | 短系数，依生成元陪集次序排列 |
| --- | ---: | --- | --- |
| 29, 13 | 4 | 2 | $(5,1,0,1)$ |
| 67, 17 | 8 | 4 | $(5,1,6,-4,0,1,-2,6)$ |
| 5, 31 | 10 | 5, 4 | $(1,1,-1,2,-2,1,0,0,0,1)$ |
| 47, 37 | 12 | 6, 4 | $(5,-5,0,7,-8,-15,4,-12,0,0,0,3)$ |

程序用旧版分圆因子作输入，以模该因子的余式得到求值矩阵。消元只使用可逆主元，对自由变量做有上限的枚举，输出再交给独立位移检查。遇到非单位、无解或尝试次数用尽应放弃这次尝试。算术存在性没有给出限时搜索的成功率。

```sh
python -m tools.half_race
python -m unittest tools.test_half_race
```

## 对费用的含义

在一位随机前端、标记缩放和恢复帧不变的情况下，`Slim.open_packet` 提供原 `Blocks` 和 `Valid` 所需的算术结果。仍需把生成、位移、符号、常数项、乘积、对齐和终检落实为有时钟的固定程序。对手可把首次非零结果安排在最后一项。

外部候选基线为 OpenAI 数学仓库 [R0222 的第 379 系列](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md)。其[整数乘法主证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/NearSquareRoot/Main.lean)采用固定多带机，[统一卷积入口](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/FourierTransform/Main.lean)采用复数算术模型。当前证明没有导入这些结论。下一步单独核算能在二进制双栈上提升的整数运算。
