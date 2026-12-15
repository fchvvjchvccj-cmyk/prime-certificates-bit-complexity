# 公开版的范围与复验方法

这份研究资料围绕 [L-prime-certificates-faster-uniform-bit-race](https://www.goldbach.tech/problems/prime-certificates/api/task?lemma=L-prime-certificates-faster-uniform-bit-race) 整理。截至 2026-12-15，严格竞速母题仍然开放。阅读入口为[项目说明](../README.md)和[按主题排列的研究目录](INDEX.md)。

## 从机器定义读到时间目标

1. 在 [Model](../BitRace/Model.lean) 查看制证、验证和随机分支的机器模型。在[冻结命题](../lean/Conjectures/PrimeCertificates/FasterUniformBitRace.lean)中，`Frozen` 为题面命名。
2. 在 [ABCD](../BitRace/ABCD.lean) 查看正确性与剩余时间目标的连接。比较 [Speed](../BitRace/Speed.lean) 和 [E、F 的分解](EF.md)，注意全输入最坏费用与每个素数上的期望费用使用不同量词。
3. 按主题查阅具体引理、反例和实验。纸笔推导、带前提的定理、有限样本与 Lean 内核核验具有不同的适用范围。早期报告会保留后来被修正的方案，以便查找失败原因。对同一路线应同时查阅后续勘误。

## 复验起点

仓库通过 [lean-toolchain](../lean-toolchain) 和 [lake-manifest.json](../lake-manifest.json) 固定 Lean 工具链和依赖。安装 elan、Git、Bash 和 Python 3 后，在独立工作目录执行以下命令可从核心模块开始复验。

```sh
lake exe cache get
lake build BitRace.ABCD
```

默认 Lake 目标只覆盖部分模块。独立研究脚本可能还依赖 C 编译器、额外数学库、前一轮的编译结果或输入清单。各轮的审计信息只对应原报告所指版本。本次发布核对了来源与代码内容，没有重新编译全部模块或运行实验。

## 两种模块布局

常规联合研究使用根目录的 [lean](../lean)，包含与 E0a 兼容的定义。统一制证各阶段还使用另一组同名定义。复验后一组时，在单独的干净副本中先把 [research/uniform/lean](../research/uniform/lean) 的模块复制到该副本的 `lean/` 下，再按对应报告确定导入关系。避免两种定义共用编译缓存。另请留意两个多项式机器对版本的同名常量，详见[算法说明](worklog/2026-12-12-uniform-pair-algorithms.md)。

## 资料处理

公开版收录研究源码、核验工具、实验脚本、反例、条件性结果及阶段报告。保留原有公开论文、参考项目和协作贡献的说明。旧报告中的分工、进度及复验数据均为历史记录。公开版没有导入原 Git 历史、个人联系方式、内部会话、访问凭据、服务器标识、原始运行日志、云盘检查点或保密提交包。

- 文献中的 `R` 加四位数字用于区分原研究快照，不能用于 Git 检出。公开库中的路径优先指向本版对应文件。历史文件名及相对行号可能随版本而改变。
- `${WORKDIR}` 指实验者自己选择的工作目录。历史报告中的命令展示原有运行次序，部分环境设置已省略。脚本中需要 `env.sh` 的实验须自行提供可信的环境配置。原实验使用的 `workNN`、`logs`、`checkpoints` 等相对目录并未随源码分发。
- 部分 Bash 脚本支持 `EXPECTED_VOLUME_UUID`，设置后会检查工作盘是否匹配。使用独立 Lean 和 Mathlib 安装的 E3 脚本通过 `RESEARCH_PREFIX` 指定同时包含 `lean/bin` 与 `mathlib/lib` 的目录，可用 `EXTRA_PYTHONPATH` 指定补充的 Python 模块位置。
- 以往报告中的源码散列和运行时间只适用于各自的原始版本和实验条件。公开版清理了注释与环境参数，不应直接按原文件散列验收。
