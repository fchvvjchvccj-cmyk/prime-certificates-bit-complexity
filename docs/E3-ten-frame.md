# E3 · 十列帧上的费马筛和实际拒绝时钟

2026-12-13，第 26 轮。接续[双步筛](E3-jet.md)，分支 `研究版`。基线 `R0212`，八列计时 `R0213`，十列费马筛 `R0214`。主要命名空间为 `BitRace.Replay.Composite.JetGate.TenFrame`。

## 结论与适用范围

令 b=149197，n=2^b−1，K=16384。上轮恰在严格筛界上的素因子 p=49831799 使这个合数逃过双步筛。位长试除、双步筛、固定轮筛和换帧预判均未将其拒绝。新门在两种实际标记上都拒绝它。

[TenReject](../tools/e3/TenReject.lean) 的 `Peek.rejects` 对每一套给定的五轨编码、扩展、三轨编码和原合法后继作业 J，给出同一份已安装的前端程序。它在这个输入的全部证书串上拒绝，精确时钟含最终停机。空串不做抽样，非空串按首位选标记，尾串任意。

| 证书 | 总步数 | 严格上限 |
| --- | ---: | ---: |
| 空串 | 3,884,816,843 | 14,840,381,830 |
| 以任一位起始 | 4,078,483,468 | 14,840,381,830 |

新作业把大输入入口 M 从 131072 提至 147456，以保证至少有十列。实际列数 N=⌊(b+K+1)/K⌋。入口内十列对应 147456 至 163838 位。更长帧放回原样，131072 至 147455 位仍需另行衔接。该样例无需后继给出任何成功保证。新门自身保素，整机是否接受素数仍取决于其他分支及后继。

## 用同一标记比较首末平方

[TenFermat](../tools/e3/TenFermat.lean) 和 [TenTable](../tools/e3/TenTable.lean) 使用 x∈{19,27}，R=2^163840，v=x/R mod n。若 n 为素数且 n+1=2^b，则 v^(2^b)=v^(n+1)≡v² mod n，允许 v 为零。用相同缩放的 Montgomery 平方链比较第 1 项与第 b 项的模 n 同余。非全一串直接放行。判据无需把 p 作为程序输入。

仅在证明样例失配时向 p 投影。2^b mod (p−1)=1790366，两个解码值在模 p 下都可逆。

| x | v mod p | v² mod p | v^(2^b) mod p |
| ---: | ---: | ---: | ---: |
| 19 | 14524435 | 28387650 | 39241661 |
| 27 | 4903629 | 40070975 | 46691289 |

[TenGate](../tools/e3/TenGate.lean) 和 [TenPath](../tools/e3/TenPath.lean) 给出恰好十列的入口。其 4078483467 步结论要求后端具有指定行为，少算一位帧边界检查。[TenPeek](../tools/e3/TenPeek.lean) 和 [TenWrap](../tools/e3/TenWrap.lean) 在读取十列后再弹出一位。若还有列，无条件恢复该位和整个前缀。恰好十列才允许按失配拒绝。放行保留初始判号及原帧，附加 983082 步。拒绝只支付 491541 步到停机指令。两者都需先付五轨换帧 2293844 步。非空串总价为 4075698083+2293844+491541，首项已经含最终停机。

这里用固定 K 和固定十列的有限控制表实现平方链的判别函数。证明了控制表存在和双栈运行，未物化巨表，未给出逐次执行 b 次大整数平方的低费用算法。[TenSpace](../tools/e3/TenSpace.lean) 把判号造成的四份后继也计入。令 W=(3K+2)N，后继地址数为 s，实际表地址数为

```text
4 ((9(W+1)+3) (2^K)^(2N) + 1) + 4s
```

K≥5、N≤12、s≤42324(2^K)^25 时，不超过旧三列扫描器加同一后继。此为局部控制表的充分条件，未核算整个 Jet 前端、换帧入口及最终程序编码。共享的输入前缀按实际读写付费，两个首位的时钟分开核算，没有把独立最坏路径相加。本轮无需算术张量几何的下界假设。

## 八列驻留的对照

[TenTrial](../tools/e3/TenTrial.lean) 的 `LengthGate.prime_path` 对素数位长证明实际试除路径计数为 d=1 至 b−1 的 ⌊b/d⌋ 之和。[TenCount](../tools/e3/TenCount.lean) 用双曲线两侧对称计数，只需求和到 386。计数为 1800437，试除费用 527219742 步。[TenFront](../tools/e3/TenFront.lean) 借运行确定性给出精确前缀 3884816840 步，含全一识别和双步筛。非空串再经固定轮筛 111546435 与抽样装帧，累计费用按含末次停机计为 4075698083 步。

[TenEntry](../tools/e3/TenEntry.lean) 证明全一串在 b≥2 时不会命中 Early.auto。[TenFrame](../tools/e3/TenFrame.lean) 对两个标记证明从起点到任意平方次数均无正负一早退。[TenBench](../tools/e3/TenBench.lean)、[TenClock](../tools/e3/TenClock.lean) 和 [TenLimit](../tools/e3/TenLimit.lean) 安装了八列驻留、段末直接拒绝的计时程序，仅用于比较。十列帧的 L≥1 次平方在非空串上总计 4078778391 + 1966182L 步。

| L | 总步数 | 上限减总步数 |
| ---: | ---: | ---: |
| 2500 | 8994233391 | 5846148439 |
| 5473 | 14839692477 | 689353 |
| 5474 | 14841658659 | −1276829 |

严格时限恰为 L≤5473。第 5473 次后最多再加 689352 步。上一轮特定五列实现的超支不适用于八列，更不能充当新费马门的下界。[TenCompact](../tools/e3/TenCompact.lean) 另对压缩程序证明从合法五轨入口到任意合规后继的时钟及 L≤5474 的局部地址界。开发中大常数的定义化简过深，改用显式列数等式分离通用运行证明和数值代入。

## 复验与续算

云端持久盘目录 `${WORKDIR}`。依赖上轮已核验库和主仓 Lucas 第 22 轮 `R0215`、第 23 轮 `R0070` 的云端构建。Lean 4.36.0。两批重编分别在独立目录进行，使用严格隐参和警告设置，逐模块 leanchecker 重放，公理只允许 propext、Quot.sound 和 Classical.choice。未重编全部依赖。

```sh
set -eo pipefail
cd ${WORKDIR}
export TEMP=$PWD/tmp TMP=$PWD/tmp TMPDIR=$PWD/tmp XDG_STATE_HOME=$PWD/state XDG_CACHE_HOME=$PWD/cache
cd work26
p=${WORKDIR}/rootfs/opt
export PATH=$p/lean/bin:$PATH LEAN_NUM_THREADS=4
bash tools/e3/ten.sh ../work25/logs/jet.build/lib | tee logs/recheck-a
bash tools/e3/ten_reject.sh "$(head -1 logs/recheck-a)/lib"
python3 -IB tools/e3/ten_checks.py
python3 -IB tools/e3/ten_reject_checks.py
```

第一批 `logs/ten.mHEkwOB3` 为 9 模块、32 项公理检查，第二批 `logs/reject.siKhA8vF` 为 8 模块、26 项公理检查。独立脚本复算 1 至 12754 的每个段长、16354 个小帧、样例模素因子投影和地址不等式。归档 `e3-final26.tar` 的本地及云端 SHA256 均为 `原校验值已省略`。从提交解包后逐一核对 21 个文件与 17 份独立编译源码，两份回归输出均逐字节一致。末次检查点 `work26/checkpoints/verified` 含 52 项，SHA256 为 `原校验值已省略`。在 work26 内只读复验可运行

```sh
sha256sum --quiet -c checkpoints/verified
(cd logs/ten.mHEkwOB3 && sha256sum --quiet -c SHA256SUMS)
(cd logs/reject.siKhA8vF && sha256sum --quiet -c SHA256SUMS)
```
