# 外部算术复用与验证范围

固定到 [OpenAI 数学仓库 R0222](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 和协作汇总 R0010。公开仓库使用 Lean 4.34.1。本分支保持 Lean 4.36.0、原题机器和费用定义不变。所有外部检查均在隔离目录进行。下列核对没有把外部结论增加为公理。

## 第 379 系列的实际取舍

| 来源 | 可复用部分 | 费用与验证状态 |
| --- | --- | --- |
| [循环卷积与归一化](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/NearSquareRoot/SynchronizedConvolution.lean) | 以 $x-y$ 为下标，变换前后按加法同构重排，证明乘积恢复 | 原模块在本项目环境通过编译与独立内核重放。下列四条定理仅有标准公理 |
| [多带整数乘法](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/NearSquareRoot/Main.lean) | 打包、按地址重排、恢复数字、限制进位 | 多个带头同时读写。尚未复验整个依赖树，未折算到本题 |
| [有限傅里叶变换](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/FiniteFourier/Main.lean) | 一批变换的共同结构 | 需要合适的域、可逆阶和单位根，电路门数无法代替位操作 |
| [统一卷积](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/FourierTransform/Main.lean) | 固定程序、选择阶与预处理一并计费 | 精确复数运算和数组寻址仍需实现。没有使用复数常数作固定控制中的免费信息 |

已单独核对 `convolution_reindex`、`transform_convolution`、`inverse_sum`、`recover_convolution`。源文件的 Git 对象为 `R0223`。使用 [OAI 证明目录](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI) 下的真实证明。`ComparatorChallenges` 中留空的挑战声明只用于对照类型。

[字母表串行化](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/NearSquareRoot/CommonAlphabetSimulation.lean)记录 $2w+(1+5w)t$ 的多带时钟，仍保留多个独立带头。冻结程序一次只能读一个输入位、弹出或写入一个栈位、输出一位或停机。即使只使用两条布尔栈，重新排列、方向切换、读取标志位和恢复帧都得逐步计时。

已核对 [数字恢复和无混叠界](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Computability/NearSquareRoot/PrecisionCarryConvolution.lean) 的 `ordinaryCoefficient_eq_cyclic`、`cyclicDigit_convolution`、`ordinaryCoefficient_lt`。原模块通过本地编译、公理核对和内核重放。Git 对象为 `R0224`。长度至少为两倍有效长度时能直接恢复普通卷积。当前判据要求回绕，计划只用一条长度 $h$ 的循环并单独证明进位界。

## 制表和数论

[第 142 系列的有限域零测试](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/build/sections/02-finite-fields.tex)用商代数同时表示未知根，检查 gcd 决定继续、判零或拆分。可尝试配合本分支的短表消元。原问题给定素数域，当前输入可能是合数。[文稿的复杂度界](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/build/sections/09-complexity.tex)远不足以推出严格竞速。本次未在 `formalization.yaml` 找到该分解主定理的 Lean 入口。

[12 月 12 日发布记录](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md)收录第 382 至 384 系列。[算术张量几何](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md)可启发高度控制，其一般张量界未列作已比较主定理。[丢番图结果](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md)和[零点分布](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md)只作线索。未将任何未经本项目复核的猜想、阈值或有效常数用于成功率或时限。

当前优先级是把对任意交换环都有效的部分独立证明，再用确定性整数打包和双栈指令时钟核验。
