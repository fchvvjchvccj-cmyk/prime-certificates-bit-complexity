# Prefix.scan 的末次 gcd 可以完全删除

[Zero.lean](../tools/e3/Zero.lean) 只导入协作仓库 **R0088** 的 `BitRace.PrefixOrder`。将该文件单独放入对应检出目录，构建依赖后执行 `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true tools/e3/Zero.lean`。命名空间为 `BitRace.ShortOrder.Prefix.Zero`。

- **check_eq** 证明对任意自然数输入、底数、请求表和可靠认证器，check 与原 test 的布尔值相同。可靠只要求认证成功推出素数。未认证的合数仍可剥除。
- **final_zero** 证明若 n 非素且原 test 发出末次互素性请求 some c，则 c = 0。原程序也可能根本不请求 gcd。
- **run** 在每次保留后检查累积余数是否为零，为零就立即拒绝。终点 **last** 只在余数非零且 seen 为假时计算主幂。旧版的成功率证明和任何逐字布尔接口可按 check_eq 重写。程序不再求 gcd，仍需维护完整模乘累积值。

## 为什么重因子也成立

在原程序走到末次检查时，有 $1<n,\ 0<a<n,\ f\mid e,\ e\mid n-1,\ a^e\equiv1\bmod n,\ n<f^2$ 以及 $0\le c<n$。增强的不变量 Vanish 为

$$
\forall q\text{ 素},\ q\mid f,\quad
\forall D\mid n,\quad D\mid a^{e/q}-1 \Longrightarrow D\mid c .
$$

保留时相应差值真的乘入了积。剥除时新指数整除旧指数，新差值整除旧差值。因而重复的 q 和后来的剥除都允许。若 $c\ne0$，由 $n\nmid c$ 选出一个 $D=p^t\mid n$ 且 $D\nmid c$。所有保留项共用**同一个**素幂 D。对每个素数 $q\mid f$，$y=a^{e/q}$ 满足

$$
y^q\equiv1\pmod D,\qquad y\not\equiv1\pmod D,\qquad q\nmid D .
$$

第三项来自 $q\mid n-1$。由 Witness.visible_root 的几何和消去，D 的某个素因子上 y 也不为 1。D 只有素因子 p，故每一项都在 p 上非平凡。于是 $a^{e/f}$ 模 p 的阶为 f，得到 $f\mid p-1$。又 $f\mid n-1$，若 n 合成，互补因子 $n/p>1$ 也为 1 模 f，推出 $n\ge(f+1)^2$，矛盾。反向由原 Pending.track 的 paid 性质得到素数上实际到达终点时余数非零。

**适用范围**　这个结论依赖保留积、总指数和互补因子的上述条件。只把每一项单独与 1 比较会丢失“同一个 p”。不得直接删除差值累积。采用冗余蒙哥马利表示时，判零须识别所有代表零的编码，例如区间 $[0,2n)$ 内的 0 与 n。判零、认证及模乘仍需真实指令计时。

## 对照

$n=561,w=4$，表为 $2,2,2,2,5,7$。底数 20 的前五次请求指数为 $280,280,280,280,112$。第五次积已归零，新版省去主幂 560 和 gcd。底数 21 走同一前五项后积为 374，仍需主幂，因主幂不为 1 而拒绝。底数 19 若先请求 5 再请求四个 2，第三次积就归零，能省两次重复幂和两次认证。以上是算术回归，561 会被很多固定小模筛先拦截。完整对照与条件计时另见 E3 的按需扫描研究记录。
