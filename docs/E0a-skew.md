# E0a · 不等长三幂与全一串回退

承接 [两段六次根](E0a-end.md)，基线 `R0112`。本地分支 `研究版`。新 [SkewRace](../BitRace/Replay/SkewRace.lean) 用一张固定双栈表提取不等长两段，证明合格素数上的失败率。这里改变了适用范围和抽样长度。长模幂、备用程序和全路径时限仍是条件。

## 为什么能放宽

写 $n-1=RTv$，$R=q^r,T=q^d$，$q$ 是已知素数，$1≤d≤r$，$0<v<R$。令 $x=a^{vR}$。接受条件是 $x≠1$ 且 $x^T=1$，均在模 $n$ 下。若合数通过，沿 $x$ 的逐次 $q$ 次幂取最后一次非一，原来的阶引理给出一个模 $qR$ 为一的真因子。保留这里额外的 $q$。写 $n=(qRi+1)(qRj+1)$，$i,j≥1$，则

$$Tv=R q^2ij+q(i+j),\qquad T\mid q(i+j),\qquad T≤q(i+j)≤q^2ij.$$

第一式迫使 $v>R$。这证明了 [SkewProbe.sound](../BitRace/Replay/SkewProbe.lean) 对所有合数可靠。对素数和非零底数，只需首项非一。对于奇数和 $q=3$，令 $y=a^{(v/2)R}$。遇 $y=±1$ 返回本次失败，否则仅当 $z=y^{T/3}$ 满足 $z=±1$ 或 $z²+1=±z$ 才接受。反向先取得素性再在域内分解，已证逐字等价。可对照 [Grau 与 Oller-Marcén 的广义 Proth 测试](https://arxiv.org/abs/1011.4836)，本处沿用本项目的可见因子证明，不从文献估算双栈费用。

## E0b 和 E0c 的入口

令 $b=n.\mathrm{size}$，$K≥16384$，$M≥8K$。对预置素数 $q≤2^{21}$，$j=2\lfloor\log_{q^6}(2^K-1)\rfloor$ 固定且为偶数。设 $n-1=q^k u, q\nmid u$，$k=3ji+l,0≤l<3j$。程序不用先求出 $k$。

1. [SkewFrame](../BitRace/Replay/SkewFrame.lean) 从五轨恢复帧出发。以 $q^{3j}$ 试除，每成功一次，第四轨乘 $q^{2j}$。提交 $i$ 次后，被除数为 $q^l u$。末余数在固定表里选出 $m=q^{\lfloor l/2\rfloor}$，再除 $m²$ 并将第四轨乘 $m$。
2. 因 $j$ 偶，$v=q^{k\bmod 2}u$ 保持原值。令 $r=2ji+\lfloor l/2\rfloor,d=ji+\lfloor l/2\rfloor$。第四轨现在是 $R$。比较 $v<R$，否则复原。命中时交付 `sheet e d N (q^l*u) v n R 0 X`。这里编码器 `d` 与指数同名但含义不同。**没有交付 T**。后继若用 $T=(n-1)/(Rv)$，须付获取它的全部费用。
3. [SkewGate.frame、bound](../BitRace/Replay/SkewGate.lean) 证明两支从原帧到出口的费用均为 $A=(i+3)((20K+8)N+4)$，其中 $N=⌈(b+2)/K⌉$，$512(A+8)≤b²$。三幂版从空栈读入，沿用三位改写。通过前筛时核验费为 `Sample.fee 6 b + Engine.pack K b w + A + B.steps n z' + 1`，$z'$ 为改写字。前筛拒绝不收 $A$ 或后继费。制证每次另算复制 $w$ 位，去掉核验尾检。成功、首项退回、末拒、备用的后继均须给出自身最坏费用。

[SkewCover](../BitRace/Replay/SkewCover.lean) 证明 $r≥⌊k/2⌋$，所以原比较命中的输入都仍合格。充分条件为 $(n-1)^3 q^{3j+5}<(q^k)^5$，即固定块宽下门槛的指数从 $2/3$ 降到 $3/5$，保留很大的固定因子。只保证比较器的包含关系，未证明新增素数无穷多。若 $(q^k)^2≤n-1$ 必回退。特别地，对 $n=2^{2m+1}-1$，$m≥4$，由提升指数公式得 $k=1+v_3(m)$，故 $3^k≤3m$。这是 E3 全一串即使漏过前筛也不能在此分支判定的原因。

## F 的计数

令 $s=b.\mathrm{size}$。本程序实读 $w=1+6s(s+1)$ 位，与一位抽样的 `Coin.solve` 分开。因为 $R≤T²$，$E=vR<T^4$，故 $E^5≤(ET)^4=(n-1)^4$，指数位长至多 $⌈4b/5⌉$。[SkewGrid](../BitRace/Replay/SkewGrid.lean) 对 $b≥131072$ 取 $k'=⌊b/(w+4)⌋+1$ 个乘积，沿用二阶矩、均衡分裂和越过模数的商计数。前筛与首项退回都落在 $12E$ 次幂核。改写三位前每个结果有八个原像，`rate` 给出 $8b·\#失败<2^w$。仅对合格素数、满足 `Backend.run/tests` 的实现成立。失败尝试次数的期望小于 $1/(8b-1)$。对其余大素数仍需失败率小于 $1/(2b)$，并分别验证所有素数和合数的 `Due` 后才能调用 `frozen`。

## 云端复验

沿用上轮已校验的 `${WORKDIR}` 依赖，Lean 4.36.0，Mathlib 锁不变。云端 CLI 检出 `R0047` 执行 `prepare L-prime-certificates-faster-uniform-bit-race --problem prime-certificates`，题面与上轮一致。运行版本由本目录下 `checkpoints/Skew*.sha256` 与 `checkpoints/cases.sha256` 固定，可用 `git log -1 -- BitRace/Replay/SkewRace.lean` 查本地提交。

```sh
cd ${WORKDIR}
base=${WORKDIR}
root=${WORKDIR}/rootfs/opt
export PATH=$root/lean/bin:$PATH LEAN_NUM_THREADS=3
export TEMP=$PWD/tmp TMP=$PWD/tmp TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
export LEAN_PATH=$PWD:$base/.lake/build/lib/lean:$root/mathlib/lib
sha256sum -c checkpoints/{skew,cases,Skew*}.sha256
for m in SkewProbe SkewGrid SkewFrame SkewGate SkewCover SkewRace
do
  f=BitRace/Replay/$m
  lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o $f.olean $f.lean || exit 1
  leanchecker -v BitRace.Replay.$m || exit 1
done
PYTHONPATH=$base/tools/e0a python3 -B skew_cases.py
```

新目录已链接上轮 `BitRace.*` 和 `BitRace/` 内的依赖文件。六模块严格编译及内核重放通过，11 项公理检查仅含三项标准依赖，日志见 `logs/`。未全仓重编。[逐列检查](../tools/e0a/skew_cases.py) 覆盖 131068 组输入与块宽、4936 条底数路径，72 组新增放行，含 18 组素数，按组计。小例 $K=10,n=21871,a=2,v=30,R=81,T=9$。小宽度只检验算法。另有 $n=3^{60000}(2·3^{30000}+2)+1$ 被 5 整除，142648 位，$K=16384,w=2053,j=3444,i=5,N=9$，新比较命中。提取含比较 23593568 步，$V=13566257758$。只试了这个大数的提取，未声称实际短字通过前筛或完成长幂。
