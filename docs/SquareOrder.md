# 无判别式的部分分解判据

[联合入口](../BitRace/SquareOrder.lean) · [实际判据](../BitRace/Replay/ProjectedOrder.lean) · [短字前端](OrderSample.md) · [上次的立方门槛](ShortOrder.md) · [研究进度](worklog/2026-12-12-bit-race-f-progress.md)

## 给协作者的结论

固定 $b=\mathrm{size}(n)$、$d=1+\lfloor3b/8\rfloor$。扫描器在 $[2^d,2^{d+1})$ 中均匀取底数 $x$。将 $n-1$ 写成 $uM$，给出 $M$ 的含重数素因子表 $l$。允许 $u$ 为合数，且不要求 $u$ 与 $M$ 互素。

**若 $b\ge131072$ 且输入为素数，除去严格少于 $1/(2b)$ 的底数，每一个其余底数都能同时通过所有 $u\le2^{\lfloor b/256\rfloor}$ 的合法分解。** 因此机器也可根据随机字选择不同的分解。证明见 [`prime_iff_ready` 和 `count_not_ready`](../BitRace/SquareOrder.lean)。门槛是充分条件，不是必要条件。

位长达到 131072 时，扫描器读取 49153 个随机位，剩余因子 $u$ 最大可取 $2^{512}$。允许留下这样的因子不代表每个输入都存在合适的大因子可留下。$u=1$ 始终合法，但此时仍要取得 $n-1$ 的全部素因子。

## 判据怎样运行

1. 计算 $y=x^u\bmod n$，检查 $0<y<n$ 和 $y^M\equiv1\pmod n$。
2. 复用协作者的 [`LargeOrder.strip`](../BitRace/EF/Criterion/Strip.lean)，从 $l$ 剥去多余因子，得到保留积 $f$ 和互素性累积量 $c$。
3. 检查 $n<f^2$ 和 $\gcd(n,c)=1$。无需除以最终的 $f$，也无需调用 `Hit`、求判别式或开方。

**可靠性。** 只要求表中每项确为素数。即使 $u$ 任取、表的乘积与 $n-1$ 无关，通过仍推出 $n$ 为素数。因为每个可能的小素因子 $r$ 必满足 $f\mid r-1$，而 $r^2\le n<f^2$ 与此矛盾。对已拒绝路径，无需补交一份完整分解。详见 `projected_sound`。

**覆盖性。** 设 $h=\lceil b/2\rceil+\lfloor b/256\rfloor$。若 $p$ 为素数且 $x$ 的阶 $t$ 大于 $2^h$，则任取合格分解，剥除得到的 $f$ 满足 $t\mid uf$。故 $f>2^{\lceil b/2\rceil}$，自然有 $p<f^2$。同时，素数上的累积量必与 $p$ 互素。对于 $u$ 的不同选择，这段证明使用同一组底数。详见 `projected_complete`。

## 失败率的整数估计

[显式因子计数](../BitRace/Replay/FactorThirteen.lean)给出 $\tau(m)^{13}\le2^{8532}m$。小素数按二幂区间收费。小于 $2k$ 的素数不超过 $k$ 个，可由 $q\mapsto\lfloor(q-1)/2\rfloor$ 单射进 $[0,k)$。对每个区间核对指数 0 至 18，之后用 $(20/19)^{13}<2$ 控制比值。

记 $D=\max_{0\le i<p}\tau(i)$，$A$ 为候选区间内阶不超过 $2^h$ 的底数集合。[同阶分组和乘积计数](../BitRace/Replay/OrderCount.lean)给出 $|A|^2\le 2^h D^3$。进而

$$
(2b|A|)^{26}\le 2^{26(1+\mathrm{size}(b))+13h+3(8532+b)}<2^{26d}.
$$

[位长估计](../BitRace/Replay/HighOrder.lean)对所有 $b\ge131072$ 验证最后的严格不等式。这个上界覆盖所有不合格的分解选择，无需按可能的分解数再做并集估计。

## 与 E2、E3 和 F 的接口

```lean
import BitRace.SquareOrder
open BitRace.ShortOrder
#check projected_sound
#check projected_complete
#check prime_iff_ready
#check count_not_ready
#check square_F
#check square_frozen
```

- `CoversSplit` 只在素数输入上要求每个字有一条合格路线，且该路线通过时后端也通过。它与 E2 一起推出严格 F，门槛可取 $131072+2a$，其中 $a$ 是素数核验的固定额外步数。
- `SafeSplit` 要求实际接受的每个大输入有一份通过检查的依据，表中元素的素性必须有证明。拒绝路径允许提前结束。
- 仍须给出同一有限控制后端、所有小输入的正确性、E2 和 E3。因子获取与认证、所有模幂、剥除、乘积、互素检查、栈帧装卸及最后拒绝均要按机器时钟计费。判据省掉了一条支路，整机胜出仍未证明。
- 原来的立方门槛和协作者的二幂前缀、判别式实现继续保留，可用于不同的分解范围和其他候选。
