# E0a　固定控制器上的模乘与连续扫描

[总览](E0a.md) · [单宽乘积](E0a-odd.md) · [逐段费用表](E0a-paths.md) · [模乘接口](../BitRace/EF/Criterion/MontLive.lean)

**结果**　对固定块宽 $K$ 和任意列数 $N>0$，已经有一台编译成重放指令的模乘机。令 $\beta=2^K,R=\beta^N$，$n$ 为奇数且 $R\ge4n$。若 $x,y<2n$，在给定交错帧上，机器经过恰好

$$
 H_K(N)=(16K+8)N^2+4N
$$

步到达后继，交付 $0\le z<2n$ 与 $Rz\equiv xy\bmod n$。它保存 $y,n$ 和两栈下部数据。它不消费未读整数与选择位，不含后继的停机或尾串检查。上式同时包含乘积和模约化。令 $N=\lceil (b+2)/K\rceil$，固定 $K$ 时一次成本为 $(16/K+8/K^2)b^2+O_K(b)$。固定多次可以通过选择 $K$ 压低这一项，随 $b$ 线性增长的次数则会使总成本达到三次量级。

## 1　按真实指令接续

[Sweep.lean](../BitRace/EF/Criterion/Sweep.lean) 的 `PC Q m` 每次从一栈取出一列写到另一栈。列头为 1，后有 $m$ 个负载位，帧尾是 0。状态含方向、固定宽寄存器和长度至多 $m$ 的接收或发送缓冲区。在最后一个读位的后续地址中选定整列的新值和新控制状态。所有表的大小只依赖编译常数和有限类型。每趟在目标栈压帧尾需 1 步，每列弹出与压入各 $m+1$ 步，读出源帧尾需 1 步。两向扫描恰 $4(m+1)N+4$ 步。回程收到列和列内位都已翻转的布局。两栈底可保有其他数据。

[Wiring.lean](../BitRace/EF/Criterion/Wiring.lean) 的 `Connected` 要求每个活跃地址逐条对应重放机 `Cmd`。完成地址可以直接指向后端，因而无需为它增加中转指令。`both_runs` 对任意后端 `Runs` 成立，时间树恰加相应次数的 `tick`。`series` 可迭代任意已给出终止标志证明的表，轮数与列数允许不同。`timed_time` 将每个证书的时间加上相同常数，`timed_credit` 把效益减去相同常数。`moduleCode` 和 `module_wired` 给出嵌入任意外部地址类型的实际控制器。

[Tags.lean](../BitRace/EF/Criterion/Tags.lean) 可以为每列再带一块不变数据，`both_attach` 证明每轮更新对主数据的投影完全相同。携带 $r$ 个附加位，每轮另花 $4rN$ 步。这可供后继使用常驻底数、标志和计数轨。

## 2　约化不变量

算法使用 [Montgomery 的乘法约化](https://web.itu.edu.tr/~orssi/dersler/cryptography/Montgomery.pdf) 和 [Koç、Acar、Kaliski 的交错思路](https://www.microsoft.com/en-us/research/wp-content/uploads/1996/01/j37acmon.pdf#page=7)。这里证明的内容是具体两栈布局、有限状态转移、真实接续与精确时钟。$n$ 在奇数路径，$n^{-1}\bmod\beta$ 只需以一块的值索引常数表。该索引由当前状态和输入的一个位决定，不调用随输入增长的查表。

`Radix.lean` 定义下列递推。

```text
T ← 0
对 i = 0,…,N−1
    x_i ← floor(x/β^i) mod β
    v ← T + x_i y
    d ← −(v mod β)·(n mod β)⁻¹ mod β
    T ← (v+d n)/β
返回 T
```

`cancel` 证明整除。`running_lt` 给出 $T_i<y+n$。`expansion` 的归纳不变量为
$$
 \beta^i T_i=(x\bmod\beta^i)y+D_i n,\qquad 0\le D_i<\beta^i.
$$
末轮 $x<R$，所以 $RT_N=xy+D_Nn<4n^2+Rn\le2Rn$。`redc` 据此同时得到范围和同余。允许 $T_N$ 比标准剩余多一个 $n$，不用在每轮末尾再扫一次做条件减法。

## 3　帧与时钟

`rows e N x y n T m` 把四个 $K$ 位块和一个标志位组成列，低列在栈顶，$m$ 取单热点二进制数。初态为 $x,y,n,0,1$。第 $i$ 轮开始时，第一轨是 $\lfloor x/\beta^i\rfloor$，标志为 $2^i$。下列两趟实现一个递推。

- 去程自低向高。第一列确定 $x_i,d$，其余列沿用相同两块。第 $j$ 列的和为 $T_j+x_i y_j+d n_j+c$，输出其低块，高块作下一进位。这里 $T_j$ 指本轮部分积的第 $j$ 块。进位范围小于 $2\beta$。标志左移一列，并保存末端溢出的标志。
- 回程自高向低。部分积和第一轨同时向低位滑动一个块。最高列分别由终端进位的低块和 0 补入。`running_lt` 保证不会遗漏有效的更高位。保留第二、三轨和标志。末轮标志越过顶端，完成地址接后继，否则回到首轮入口。

[MontDigit](../BitRace/EF/Criterion/MontDigit.lean)、[MontPass](../BitRace/EF/Criterion/MontPass.lean)、[MontBack](../BitRace/EF/Criterion/MontBack.lean)、[MontFrame](../BitRace/EF/Criterion/MontFrame.lean) 依次给出表、进位、回程和一轮的证明。`Mont.multiply` 以 $m=4K+1$ 调用 `series` 共 $N$ 次，交付布局 $0,y,n,T_N,0$。

## 4　从空栈验证一次普通乘积

[指令解释器](../tools/e0a/machine.py) 的 `run` 每次只执行冻结 `Code` 的一条指令，控制表 `product_table` 不持有输入长度。在块宽为 1 时遍历包括错误分支在内的跳转图，得到 20,759 个地址。对 $1\le n\le15$ 和长度 $0,\ldots,2b+1$ 的所有串共 9,345 组逐条执行，核对接受、拒绝和时钟。另测 0、截断、尾串、溢出、填充和改变证书位。装载器的这部分是程序实验，Lean 证明了装载后内核与指定装载费用公式的数值界，没有形式化该 Python 装载器的轨迹。

| $K$ | $b$ | 证书位数 | 自空栈到停机 | $V(b)$ |
|---:|---:|---:|---:|---:|
| 32 | 2048 | 4096 | 2,161,286 | 2,804,028 |
| 32 | 2049 | 4160 | 2,228,825 | 2,805,053 |

测试输入为 $(2^{\lfloor b/2\rfloor}-1)(2^{\lceil b/2\rceil}-1)$，每列按低位在前给出两个因子的块，最后一列补零。此处判断精确乘积相等，不能拿它的接受当作素性证明，也没有把这张证书放进随机选择树。

## 5　云端复验

独立盘 `${WORKDIR}`，在 `work/` 运行 `python3 -B -u tools/e0a/machine.py`，对应 `logs/pc1.log` 和 `checkpoints/pc1.sha256`。模乘阶段的源码归档 `inputs/e0a-mont.tar`，SHA-256 为 `原校验值已省略`。

云端在 `work/` 运行 `lake build`、入口严格编译和 `bash tools/bit-race-d3/check.sh --replay`。247 项构建通过，121 模块共 3,588 个声明与 8 条独立检查定理通过公理审计，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。含 `Audit` 共 122 项内核重放通过。`checkpoints/mont.sha256`、`checkpoints/mont-audit.sha256` 已复核，日志见 `logs/{build,strict,replay}-mont.log`。
