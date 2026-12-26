# 反转相加研究的证明与复核

[English](README.md) · **简体中文**

[项目首页](../../README.zh-CN.md) · [进制表](../bases.zh-CN.md) · [成果索引](#成果索引) · [归档记录](../submission-status.md)

本页汇总主证明、具体起点目录和 19 个研究附录。研究对象是按标准进制展开的正整数，不补前导零。统计多次回文时，遇到回文后继续相加。

Lean 4.35.0 与 Nanoda 0.4.19 核验了 **562 项不同的具名结果**（主证明 179 项，附录 383 项），另有 209 个具体起点定理，其中 72 个属于奇数进制。各证明的依赖闭包相互重叠，声明数量不能直接相加。允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。检查器也拒绝了提供的故意改坏的证明。部分程序生成的数据在 Lean 内核中核验，具体范围见各附录。有限轨道计算、部分计数和张量估计、完整的原生周期搜索另有核查路径。

## 还原可运行的副本

在仓库根目录用一个尚不存在的输出目录开始。仓库直接保存可读源码，用 XZ 压缩大型表格和证明导出文件，无需 Git LFS 或单独的数据服务。请在**还原后的目录**中运行附录命令，此时压缩输入和固定版本的 ZIP 依赖已经重建。

~~~sh
python3 -I -B docs/verified/restore.py
cd build/verified
sha256sum --quiet -c SHA256SUMS
python3 -I -B verify_bundle.py
~~~

[还原脚本](restore.py)仅依赖 Python 3.11 或更高版本的标准库、完整的工作目录和本地磁盘，无需 Git 历史。请预留数 GiB 空间。使用 `--output DIR` 可指定新目录，`--zip` 会在 `DIR/repacked` 中重建外层 ZIP，并核对字节是否完全一致。用于复现的 zlib 见 [distribution.json](distribution.json)。如果本地 zlib 生成了不同的压缩字节，核验会失败。还原期间不联网。

两个嵌套包保留了较早的[研究版本](https://github.com/TabNahida/LychrelF/commit/da9da84de4bebf6241cdb3a88b85be5a00175b89)。[support.zip](support.zip) 保存原始清单、后来变更或移除的文件原件、中文离线审阅材料及其界面测试。未改动的文件直接来自工作目录。在还原目录内运行 `sha256sum`，其中 `SHA256SUMS` 对应原始包及当时的排版。当前构建方式见 [xmake 指南](../native-search.zh-CN.md)。

[验证记录](verification.json)列出文件标识、完成日志和测试数量。原始日志记录的是当时的版本和归档状态，不能用来证明较新版本已经经过同样的检查。

### 重新核验证明

用 elan 安装上述 Lean 工具链，并准备 `leanchecker`、`leanexport` 与 `nanoda_bin`。无需 Mathlib。以下命令假定当前目录为 `build/verified`。前两条分别从导出文件和 Lean 源码核验同一组定理。

~~~sh
python3 -I -B appendix-hit/verify_hit.py --saved
python3 -I -B appendix-hit/verify_hit.py
python3 -I -B appendix-middle/verify_middle.py --saved
python3 -I -B appendix-exact/verify_exact.py --saved
~~~

最后一条可能耗时数小时。各附录提供从源码构建的完整命令，以及 C++20 和 Python 的交叉核验步骤。计算对照会用到 GCC、Clang、GMP 和 OpenMP。复核主证明及具体起点时，在还原目录内解压 `LychrelF-proofs-825bf77add70.zip`，按其中的 README 执行。检查旧 Git 对象的历史脚本需要完整克隆。只核对哈希不会重新运行实验或证明内核。

## 成果索引

| 主题 | 证据与范围 |
|---|---|
| 定义 | [两种起始时间](../positive-steps.zh-CN.md)、[前驱](../five-chains.zh-CN.md)和[计数差异](appendix-conventions/README.zh-CN.md) |
| 任意进制 | [一步回文判据](appendix-hit/README.zh-CN.md)、[更长位数的有限轨迹](appendix-lift/README.zh-CN.md)、[七位目标的时间范围](appendix-window/README.zh-CN.md) |
| 明确起点 | [主证明指南](../formal-suite.zh-CN.md)、[分进制的 209 项证明](../bases.zh-CN.md#经内核核验的起点)、[目录](../catalogue-lean.zh-CN.md)、[具体数位](catalogue/starts.tsv) |
| 四进制 | [290 的 4,194,304 步检查](appendix-290/README.zh-CN.md)。从第 1 步检查时最小值为 255，严格定义下为 290 或 318 |
| 十进制回文 | [增长与 196](appendix-orbit/README.zh-CN.md)、[前缀界](appendix-density/README.zh-CN.md)、[权重为七时的最优截距](appendix-seventh/README.zh-CN.md) |
| 前十二项纪录 | [最早步数](appendix-peaks/README.zh-CN.md)、[早期出现时序](appendix-early/README.zh-CN.md)、[分类表](appendix-middle/README.zh-CN.md) |
| 第十二项纪录 | [空间证书](appendix-strip/README.zh-CN.md)、[无条件 Lean 定理](appendix-exact/ExactRecords.lean)、[时间证书](appendix-exact/README.zh-CN.md)、[独立计数](appendix-equality/README.zh-CN.md) |
| 固定两端、单段增长 | [十进制障碍](appendix-decimal/README.zh-CN.md)、[严格增长](appendix-strict/README.zh-CN.md)、[周期排除计算](appendix-frontier/README.zh-CN.md) |
| 矩阵秩 | [带标记的游走](appendix-atg/README.zh-CN.md)、[纪录输入的数位顺序](appendix-paired/README.zh-CN.md)、[早期前驱张量](../entrance-tensor.zh-CN.md) |

频率界限制未来出现回文的次数，仍然允许 196 首次到达回文。六进制 56 和十进制 52 的周期下界只适用于固定两端、单段增长模型。秩结论针对指定的矩阵展开方式。

## 版本与来源

[证明版本](https://archive.softwareheritage.org/swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/)于 2026 年 12 月 20 日存档。[早期证据梳理](../release-evidence.zh-CN.md)区分前人工作、已证明的结论和实验观察。引用 [LychrelF](https://github.com/TabNahida/LychrelF) 中的具体结果时，请指明准确版本。项目附有[许可证](../../LICENSE)。OpenAI Codex 协助了研究、编程、形式化、验证与写作。这些检查只支持相应的数学与计算结论，不代表首创性认定、作者本人审查或同行评审。
