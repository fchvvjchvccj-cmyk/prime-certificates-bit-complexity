# 只需固定比例成功的制证路线

[完整条件](../BitRace/FixedFraction.lean) · [重试收费](../BitRace/Replay/Frequency.lean) · [固定控制下界](../BitRace/Replay/RateFloor.lean) · [精确时限](ExactRace.md)

## 一成成功的充分条件

固定 $K\ge16384$、$M\ge8K$。给出一个有限控制后继，满足[交错帧的实际执行要求](CompletePrefix.md)。以下条件一起足以推出原题。

- 每个大素数上，全部等长随机字中至少十分之一成功。前筛拒绝的字也算进分母。等价的整数条件是 $10\,\#\mathrm{good}\ge2^d$。
- 在素数输入上，成功的后继至多花 $\lfloor b^2/2\rfloor$ 步，失败的后继至多花 $\lfloor b^2/512\rfloor$ 步。前筛直接拒绝时后继用时为零。
- 接受必定可靠。非素数上每条到达路径都满足[精确剩余时限](ExactRace.md)。非素数无需满足上面的廉价失败条件。

**尚未构造满足这些要求的后继。** 这条定理不要求覆盖每个大阶底数。原先[高阶覆盖路线](CompressionBarrier.md)上的比例下界以覆盖假设为前提，两者可以并存。

## 如何计费

设每次尝试共同支付的前端费用为 $H$，成功后继上限为 $s$，素数上的失败后继上限为 $f$。若成功概率至少为 $1/(r+1)$，平均每次成功对应的失败次数至多为 $r$。因此只需

$$
H+s+r(H+f)<U(b).
$$

这一不等式允许各路径费用和成功标志相关。每次重试都从头支付 $H$。十分之一方案取 $r=9$，利用 $H\le b^2/69$ 得到

$$
H+s+9(H+f)\le (10/69+1/2+9/512)b^2<2b^2/3<U(b).
$$

在 $K=16384$、$b=131072$ 时，按精确的 $H=166318246$ 计算，制证期望上界为 10,555,106,940 步，低于 $U=11,454,064,448$。这是假设命中率和时间界均成立时的费用核算。

## 任意固定正比例

对任意预先选择的整数 $r\ge1$，取 $K\ge\max(16384,2832(r+1))$，起点仍为 $M\ge8K$。在相同可靠性和非素数时限条件下，成功率至少 $1/(r+1)$、成功上限 $b^2/2$、失败上限 $b^2/(12r)$ 即可。此时 $H\le b^2/(12(r+1))$，上述三项合计不超过 $2b^2/3$。

举例，选择百分之一的成功率时可用 $K=283200$，起点为 2265600 位。实际状态数会随固定块宽大幅增长。这个结论只允许在设计机器时选定一次参数。

反过来，固定当前机器和块宽之后，严格 F 必须满足

$$
\Pr(\text{成功})>645/(4K).
$$

因为每次尝试都支付 $H\ge28b+215b^2/(2K)$，而 $U\le2b^2/3+8b$。例如 $K=16384$ 时，成功率必须超过 $645/65536$。随位长趋于零的命中率无法支撑这台固定前端。

## 复核

```lean
import BitRace.FixedFraction
open BitRace.Dispatch.Job
#check rate_floor
#check frequency_iff
#check by_frequency
#check tenth
#check any_constant
```

```sh
lake build BitRace.FixedFraction
python3 tools/fixed_fraction.py
python3 tools/fixed_fraction.py --failure-ratio 99
python3 -B -m unittest -v tools.test_fixed_fraction
bash tools/bit-race-d3/check.sh
```
