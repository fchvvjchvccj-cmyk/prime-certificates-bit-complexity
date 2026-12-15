# E0a　一次六分之一幂、两项复用与受限联合窗口

本地 `研究版`，承接 [三元积与重试](E0a-triples.md)。使用主仓 `./` 的三批原始成果，分别是 `R0064` 的双向窗口、`R0108` 的三幂提升、`R0109` 的跨侧判据。33 个增量模块已按原件接入独立工作树 `lean/Race*.lean`，未修改主仓。以下桥接与分流为本分支的新证明。

## 给协作者的接口

- [SixPacket](../BitRace/Replay/SixPacket.lean) 的 `BitRace.ShortOrder.Prefix.Reuse.Sixth.equivalent` 对任意余表证明融合前后最终布尔值相同。`before` 给出根匹配时原程序完整的请求报告。`select_eq` 对所有输入、任意列表有效，只要求认证器可靠。[SixJob](../BitRace/Replay/SixJob.lean) 的 `Sixth.on_frame` 对应真实前端，底数是解码后的标记字。
- [SixAll](../BitRace/Replay/SixAll.lean) 的 `all_three` 证明两种强根给出每个素因子的三部同余。`Sixth.strong`、`positive` 可接 E3 的单判别式。`Sixth.cross_ready` 已把真实标记字接到 `Cross.choose_iff` 和 `Cross.Free.basic_iff`。未假设同一个含零因子的模环中任意六次单位根都有四选一分类。
- [SixWindow](../BitRace/Replay/SixWindow.lean) 的 `Window.fit`、`bounded`、`exact` 和 [SixProgram](../BitRace/Replay/SixProgram.lean) 的 `Window.block` 把小窗口分支与原 `Reuse` 放在同一抽样树上。最终归约仍要求可靠取因子、逐路径真实运行与计时。单凭归约不产生这样一张机器表。
- [FrameTags](../BitRace/Replay/FrameTags.lean) 的 `BitRace.Frame.Watch.tape`、`frame`、`fused` 是三种不同入口。`Aware.job` 封装额外收费的真实读帧，`Aware.actual` 给出精确成本。它不改 F 的固定前端。

## 四类根和扫描状态

令 $n-1=6h$，$b\ge6$，$0<a<n$。原头两个请求为 2 和 3，认证器对 3 返回真且只通过素数。实际取 $a=g$，$g=XR^{-1}\bmod n$。求 $z=g^h$，先比较 $\pm1$，否则算一次平方。后继状态为 $(e,f,c,\mathrm{seen})=(fh,f,1,\mathrm{true})$。

| 分类 | $z^3$ | 原始第一个和第二个请求指数 | $f$ | 后继解释 |
|---|---|---|---|---|
| $z=1$ | 1 | $3h,h$ | 1 | 各剥一层 |
| $z=-1$ | −1 | $3h,2h$ | 2 | 保留 2，剥一层 3 |
| $z^2+z+1=0$ | 1 | $3h,h$ | 3 | 剥一层 2，保留 3 |
| $z^2+1=z$ | −1 | $3h,2h$ | 6 | 同时保留 |
| 以上皆否 | 不推断 | 原报告可能继续运行 | 0 | 融合版立即拒绝 |

最后一行对素数不可能。域内 $z^6=1$ 且四个因子之积为零。若原算法在该行最后能接受，`Reuse.sound` 会给出素性，与该分类矛盾。若 $a^{n-1}\bmod n\ne1$，`Sixth.bad_frame` 还给出精确的新报告 `⟨false,[h],[],none⟩`。这里一次平方、线性比较、表检查和栈搬运不在报告的通用幂字段中。

因 $n$ 与 6 互素，2 和 3 在模环上为单位。正强根时 $(z-1)(-z-2)=3$，负强根时 $(z^2-1)(-z-1)=3$。保留 2 的差值为 $-2$。`Sixth.same_scan` 对累计寄存器满足互相整除的两组状态，逐条证明其后续整个 `Report` 相同。故四类匹配时，原前两项差值乘积可重置为 1。对于后续重复的 2 或 3，已在 $f$ 中的因子可按 `Reuse.jump` 扩张，仍须处理整除、更新和停止条件。完整表若有非法项，仍按原扫描器拒绝。

与 E3 的 `LiftReuse.report` 相比，后者只消费第一项并保持后续完整报告，需要在其余根情形补立方。本分支同时消费 2、3，对不匹配情况只要求最终接受值相同，因而可以省掉该立方。首项不是这对因子时不能直接替换。

## 不分解其余部分的用途

对任一 $q^e\mid n-1$，若 $a^{n-1}=1$ 且 $a^{(n-1)/q}-1$ 是单位，则每个 $p\mid n$ 的素因子上均有 $q^e\mid p-1$。证明时取模 $p$ 的实际阶 $o$。若 $q$ 整除 $(n-1)/o$，单位会映成零。故整段素幂都整除 $o$。本算法不求阶。

负强根同时支持 $D=2^e3^j$。正强根支持 $3^j$，结合奇素因子的奇性得到 $D=2\cdot3^j$。两部亦可由不同见证取得，无须达到最大赋值。已知 $n=Du+1$、$n<D^3$ 时，单个 `Hit D u 0` 的未命中与素性等价。弱根不能提升三部。`n<D³` 独自不保证任何接受结论。

若 $n\bmod4=3$、$n\bmod3=1$、$n+1=2^{s+2}u$ 且 $u$ 奇，给定 $3^j\mid n-1$，第五轮的联合筛只需 `LeftRule n (3^j)`。两种强根都可供给这个证据。原来固定底数 2 的充分性仍保留，实际标记底数不需要先检查它的 Jacobi 符号。双符号筛允许弱根回退。$s=0$ 时后继模 4 的正负一条件自动成立，$j\le1$ 时 `no_power` 直接化到无前驱幂、无 Lucas 迹的双符号筛。

### 窗口上限与费用

`Window.route` 在合法参数下使用如下顺序。$Z$ 是实际选定的枚举上限，取得宽度也要付费。

~~~text
若双符号宽度 H₃ ≤ Z，直接返回 Free.basic
若 j ≤ 1 或 min(前驱宽度 C，联合宽度 H) > Z，按原表回退
求 z = g^((n−1)/6)，判别四类
若无匹配，拒绝
若为任一强根，在 C 和 H 中选较小的一侧
若为弱根，从 (fh, f, 1, true) 扫描余表
~~~

原表回退可以调用 `select`，此时原表的具体内容决定是否又需要六分之一幂。`skip` 仅保证窗口选择器本身没有为这条回退预付长幂。`Window.exact` 保证窗口结束时布尔值等于素性判定，弱根转入余表时等于原 `2::3::l` 的结果。只有实际消费分解表的高阶素数字才要求 `Supply`，同一字只按命中的一条分支计费。其余大整数可走 `Plan.direct`。枚举数有界不推出真实时间有界，尤其不能把计算 $C,H$、开方、乘回、选底或后继 Lucas 迹从账中去掉。

[FrameWatch](../BitRace/Replay/FrameWatch.lean) 与 [FrameDigest](../BitRace/Replay/FrameDigest.lean) 使用原五轨列宽 $5K+1$，连同每列标记和帧尾，实际总长 $(5K+2)N+1$ 位。有限状态取模 $W=120\cdot3^B$ 的部分和与位权。前向每列用固定的 $K$ 位数字更新，回程复位。可得到 $n\bmod120$、奇数的截断 $v_3(n-1)$、截断 $v_3(\lfloor(n+1)/4\rfloor)$。`route_exact` 核实第五轮的标签读出。$B$ 必须在编译时固定，不会随着输入扩大。

| 入口 | 输出和适用范围 | 真实时间 |
|---|---|---|
| 原始低位整数带，双向分流器块宽 16 | A 栈高位在顶，B 空 | $\le2b+\lfloor b/4\rfloor+2$ |
| 已经恢复的 `Frame.ready`，块宽 $K\ge16384$ | 帧完整保留，整数和 B 空 | $(20K+8)N+4\le26b$，要求 $b\ge8K$ |
| 与原比较复位并行 | 同时产生原比较位和字段 | 整个动作仍为 $(20K+8)N+4$，须更换控制状态及出口 |

前两项不能互相挪用。固定前端接口采用第二项。`Window.block` 要求 $23(26b+T_{\rm rest})\le15b^2$，适用于包括失败、合数和所有真实到达字的后继。已验证的比较复位融合有独立 `Runs`，未替换固定前端。后端仍未证明达到这一预算。

## 独立云端核验

独立盘 `${WORKDIR}`。每一批原件取自主仓指定提交，用 `git archive` 按依赖取文件，在云端逐模块用 `lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ...` 及 `leanchecker -v`。编译顺序即本分支 `lakefile.toml` 中 `RaceBandFilter` 至 `RaceCrossAudit` 的各批次顺序。原件与 `R0109` 的 Git 对象逐个匹配。保留严格构建的对象，避免 Lake 重建引起字节差异。

| 原件 | 独立模块数 | `inputs/e0a-*.tar` 的 SHA-256 |
|---|---|---|
| `band13` | 9 | `原校验值已省略` |
| `lift92` | 13 | `8c15d930628e677b3e7b1b5bdb0772512c8fbc5c9499edc08be47d4457eeed6e` |
| `cross5` | 11 | `a19d0e24f406c2405e7dc2692e0638725a7309a794fc03e61b97abf60c48ca9c` |

在云目录分别用 `sha256sum -c --quiet checkpoints/cross33/<批次>.sha256` 复验。整包基线 `R0110`，本地源树 `R0111`。`inputs/e0a-sixth.tar` 的 SHA-256 为 `原校验值已省略`。

在 `work` 内运行 `lake build`、严格入口 `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true BitRace/PrefixRace.lean`、`bash tools/bit-race-d3/check.sh --replay`。685 项构建、343 个模块的 9454 项声明、8 项冻结一致性和 344 次重放均通过。依赖只见 `propext Classical.choice Quot.sound`。完整日志 `logs/{build,strict,replay}-sixth.log`，审计目录 `work/.lake/bit-race-d3.uaWAhzBI`。从 `sixth-snapshot` 用 `sha256sum --quiet -c ../checkpoints/sixth.sha256` 和 `sha256sum --quiet -c ../checkpoints/sixth-audit.sha256` 复核通过。
