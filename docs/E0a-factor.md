# E0a 固定素数的实际提取与平方部分判据

工作基线为 `R0034`，题号 `L-prime-certificates-faster-uniform-bit-race`。入口见 [FactorRace](../BitRace/FactorRace.lean)。本轮实现了取得一个固定素因子的全部重数、按成对幂块分离平方部分、比较和复位。真实长幂时钟和不适用输入的通用后继仍未解决。

## 供 E0b 和 E3 调用

从 `Frame.ready e d N n X` 出发，\(K\ge16384,\ M\ge8K,\ b=n.\mathrm{size}\ge M,\ N=\lfloor(b+K+1)/K\rfloor\)。沿用同一恢复帧。整数带和 B 栈空，A 栈低块在先，第五轨 \(X=8(2^\ell+w)+3\)，\(\ell=1+\lfloor3b/8\rfloor\)。实际底数 \(a=XR^{-1}\bmod n,\ R=2^{KN}\)。编码 `e,d` 在构造整个程序时选定，所有提取程序对任意合法的同一对编码成立。前筛拒绝时不调用后继。完整首读、偶数及 1 交给现有 [Dispatch](../BitRace/Replay/Dispatch.lean)，保留有界前缀表。表的大小依赖 \(K,M\) 和预定素数 \(q\)，与 \(b\) 无关。

写 \(n-1=q^ku,\ q\nmid u\)，\(q\) 为一枚固定的已证明素数。`Factor.exists_factor` 和 `unique` 说明分解存在唯一。执行时无须得到 \(k,u\) 或额外证书。`Nat.factorization` 只出现于后置条件和时钟的数学描述。

- [Factor.factor](../BitRace/Replay/FactorPrime.lean) 一次提取整块 \(D=q^h<2^K\)。设 \(h=\lfloor\log_q(2^K-1)\rfloor\)。停机交接的五轨为 \(q^{k\bmod h}u,u,n,q^k,X\)，标志清零。后继控制还可见 \(q^{k\bmod h}\)。精确收费 \((\lfloor k/h\rfloor+2)C\)，\(C=(20K+8)N+4\)。[paid](../BitRace/Replay/FactorClock.lean) 在 \(q\le 2^{128}\) 时，另加一次往返和八步，仍不超过 \(\lfloor b^2/512\rfloor\)。
- [Half.factor](../BitRace/Replay/HalfFactor.lean) 和 [Half.frame](../BitRace/Replay/HalfFrame.lean) 用 \(j=\lfloor\log_{q^2}(2^K-1)\rfloor,\ D=q^{2j}\)。置 \(T=q^{\lfloor k/2\rfloor},\ v=q^{k\bmod2}u,\ z=q^{k\bmod(2j)}u\)。若 \(v<T\)，交还 `sheet e d N z v n T 0 X`，否则交还逐位原样的 `Frame.ready`。含 [比较和条件复位](../BitRace/Replay/HalfGate.lean) 的 `Half.price` 精确为 \((\lfloor k/(2j)\rfloor+3)C\)。`Half.bound` 在 \(q\le2^{64}\) 时保证这笔费用再加八步也不超过 \(\lfloor b^2/512\rfloor\)。
- [Half.Backend.job](../BitRace/Replay/HalfJob.lean) 把两支后继接入同一个 `Dispatch.Job`。命中支路要求判据逐字一致，未命中支路需另供可靠性和大阶覆盖。`Backend.block` 要求 \(K=16384\)，每条实际到达的后继总步数不超过 \(13b^2/20\)，再加提取仍满足 \(23T_{\rm all}\le15b^2\)。这条是充分条件。尚无符合该条件的全域后继。

### 控制流程与不变量

1. 正向首趟把奇数 \(n\) 的最低块减一，其他块照抄，累积量置一。反向高位先读，有限表处理 \(c2^K+x_i\) 的商和余数，写试商。试除不覆盖被除数。控制只留小于 \(D\) 的余数。
2. 若余数为零，下一正向趟把试商提交为被除数，并把第四轨乘 \(q^j\)。成功 \(i\) 个完整平方块后，第四轨为 \(q^{ji}\)，被除数为 \((n-1)/q^{2ji}\)，二者之积小于 \(R\)。反向继续试除。完整幂版乘数改为 \(D\)。
3. 非零余数 \(r\) 确定 \(m=q^{\lfloor\log_q(\gcd(D,r))/2\rfloor}\)。这是对固定块的有限函数。最后一趟正向乘 \(m\)，反向将仍保留的被除数除以 \(m^2\)。若 \(k=0\) 同样停在此处，\(T=1\)。该表没有免费计算大整数最大公因数。
4. [Half.step](../BitRace/Replay/HalfGate.lean) 正向比较第二、四轨，每个不同的更高块覆盖此前标志。反向命中则照抄，漏过则从未动的 \(n,X\) 重建原帧。固定状态跳转由上一步的真实读写完成。`Runs` 保留任意原栈底及带尾。

多个预定素数若逐一尝试，必须逐次累加，不得把单枚素数的成本当成整张表。任意输入给出的新素数还需要取得、检查及认证。没有假设这些费用为零。

## 两个端点的判素

[SquarePart.sound](../BitRace/Replay/SquarePart.lean) 的参数为 \(n>1,\ n-1=T^2v,\ T=q^s,\ v<T\)。执行

~~~text
x ← a^(vT) mod n
若 x = 1 则拒绝
y ← x^T mod n
仅当 y = 1 时接受
~~~

若合数通过，素数幂阶见证给出某个真因子 \(d\equiv1\bmod T\)，其互补因子也满足同余。写 \(n=(Tr+1)(Ts+1)\)。由 \(Tv=Trs+r+s\) 得 \(rs<v\)，同时 \(T\mid r+s\)，从而 \(T\le r+s\le rs+1\le v\) 矛盾。边界 \(v=T\) 有真因子 \(T+1\)，程序采用严格比较。既无逐次找第一根，也没有 Lucas 迹、欧几里得判别式和最终大整数最大公因数。旧 `rise` 逐轮检查下界不直接适用。

对素数用费马小定理回验。仅需首投影非一。由于 \((vT)^3<2^{2b}\)，[width、cover、rare](../BitRace/Replay/SquareRate.lean) 证明投影指数最多 \(\lceil 2b/3\rceil\) 位，并覆盖原三元积大阶集合。对每一个满足该条件的大素数，未加门时，包含前筛的总失败质量小于 \(1/(2b)\)。沿用全部 \(\ell\) 位选择，成功证书只写这些位。若只放行一类，必须从全部字中扣除另七类的质量，不能声称有同样的成功率。\(q\) 固定且 \(v\ge T\) 时，上述判据没有给出素数覆盖。

## 给 E0c 的逐路径账

\(H=\mathrm{Dispatch.fixed}(K,b)\) 覆盖首读、随机选择、复制、整帧装载、五次低阶模乘、复位和公共停机。\(A=\mathrm{Half.price}(K,n,q)\)，\(P(E)\) 表示真正装好相应数据后计算幂并保留所需结果的全部费用，\(L_1,L_2\) 含取得指数位、换轨、携带常量、判定冗余代表及本段清理，不得与 \(P\) 重算。下表不加三位分流。若分流，选中另加八步，未选中只付门的拒绝价。

| 实际路径 | 单次制证收费 | 解释 |
| --- | --- | --- |
| 素数成功 | \(H+A+L_1+P(vT)+L_2+P(T)\) | 命中且两项通过 |
| 素数命中支路最晚失败 | \(H+A+L_1+P(vT)\) | 首投影为一。前筛拒绝只付 \(H\) |
| 奇合数迟拒 | \(H+A+L_1+P(vT)+L_2+P(T)\) | 回验不等于一。也可更早拒绝 |
| \(v\ge T\) | \(H+A+T_{\rm other}\) | 原帧恢复，后继唯一实际运行的计时另证 |

完整重放叶核验费等于对应制证费减 \(\ell\) 再加一。成功串追加一位后同耗时拒绝，所以 E2 仍限制该成功路径。完整叶费用按选择概率求和，除以实际成功质量才是包括重试的期望。漏过支路和合数路径均无通用时限证明。

主仓 `R0035` 的 [LucasPair](../lean/LucasPair.lean) 已在本树复验。三轨且准备好控制带，连续 \(j\) 次平方的保留带尾收费 \(j(P+1)\)，\(P=\lceil N/2\rceil((12K+8)N+4)\)。清带版付 \(jP+L\)。三轨有别于上面的五轨。奇数次乘法、初末检查、换帧和装带须据实计费。若二进制幂从首个一开始，每次平方实际付此 \(P\)，[HalfBill](../BitRace/Replay/HalfBill.lean) 证明

- 首投影需要 \(b\le2(j+1)\)，仅平方已经至少 \(23b^2\)。
- 末回验需要 \(b\le3(j+1)\)，仅平方已经至少 \(15b^2\)。
- 两者中任一真实执行都足以违反 `Remaining`，允许固定 \(c\le b\)。这里未把奇次乘法收费为平方。结论有实现前提，不排除改写指数、跳过回验或避免逐次完整扫描。

## 云端复现与交叉核验

[回归脚本](../tools/e0a/factor_frame.py) 对 \(K=6,7,8,10\)，每个可容纳的 \(q\in\{2,3,5,7,11\}\)，小奇数 \(3\le n<4096\)，共 38893 组逐列测试，175 组进入平方部分支路。小尺寸只用于测试列运算。\(K=8\) 且字值保证在范围内的子集，素数在前筛、投影、回验终止次数为 2、6、168，合数为 27、19、562。素数回验均接受，合数回验均拒绝。

E3 `R0036` 的特例 \(n=2\cdot3^{82870}+1\)，真因子 13043，\(b=131347,\ K=16384,\ N=9,\ \ell=49256\)。实算 \(H=166322233,\ C=2949196,\ P=8847740,\ V=11501762654\)。完整提取 \(h=10337\)，十趟往返共 29491960 步。平方提取 \(j=5168\)，含比较十一趟共 32441156 步。比较后剩余 \(V+\ell-H-1-A=11303048520\) 步，未扣门。\(T=3^{41435},v=2\)，首投影与回验指数各 65674、65673 位，逐次配对平方的费用分别为 581057629020、581048781280，另各有 32686 次乘法。偏移 0 至 7 的单位字均过前筛，末次回验模 13043 余数依次为 3580、9931、5713、2371、4624、9980、7968、1177。因子仅供离线核对，本程序没有试除它。该输入与 E3 `3316842` 的固定因子 65537 无界族不同。

另接主仓 `R0037` 的 [Duo](../lean/RaceDuoSound.lean) 模块，把旧 `Strip` 名称适配为 `EuclidStrip`。原成功率用更长选择字，不直接移到标记短字。双投影后续的改进另记。

源树 `R0038`，归档 `inputs/e0a-factor.tar` 的 SHA-256 为 `原校验值已省略`。云端 `${WORKDIR}`，Lean 4.36.0 和原 Mathlib 锁。`work` 内运行

~~~sh
python3 -B -u tools/e0a/factor_frame.py
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true BitRace/FactorRace.lean
bash tools/bit-race-d3/check.sh --replay
~~~

877 项构建、439 模块、12117 项声明、8 条冻结核对、440 次内核重放通过，仅见 `propext Classical.choice Quot.sound`。`logs/{build,strict,replay}-factor.log` 和 `logs/factor_frame.log` 留在数据盘，审计目录 `work/.lake/bit-race-d3.fUiRDBAA`。在 `factor-snapshot` 复核 `sha256sum --quiet -c ../checkpoints/{factor,factor-audit,factor_frame}.sha256` 通过。
