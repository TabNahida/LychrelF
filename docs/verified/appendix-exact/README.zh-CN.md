# 第十二项十进制纪录及证书全部前提的证明

[English](README.md) · **简体中文** · [专题索引](../../topics.zh-CN.md)

[研究导航](../../README.zh-CN.md) · [全部附录](../README.zh-CN.md#成果索引) · [复算前先还原证明包](../README.zh-CN.md#还原可运行的副本)

令 $H(n,t)$ 表示第 1 步至第 $t$ 步出现回文的次数， $H_0(n,t)$ 则将起点也计入。每次出现回文后都继续迭代。十进制下的映射为 $T(n)=n+\mathrm{rev}_{10}(n)$。

对于 **每一个正整数** `n`， [ExactRecords.lean](ExactRecords.lean) 证明了 `FourPhase.Prefix.Exacts.classification`。

```math
\begin{aligned}
H_0(n,52)=12 &\iff n \text{ is a placement},\\
H(n,53)=12 &\iff T(n) \text{ is a placement}.
\end{aligned}
```

一个放置是由完全由 `10001` 构成的回文数，其中连续复制之间至少有 19 个零，或至少有 21 个零。单个复制是被允许的。等价地，起始位置之间的距离为 24 或至少为 26。距离 25 被排除。参见归纳定义 [StripWords.lean](../appendix-strip/StripWords.lean)。例如， `10000 → 10001` 在各自约定下以连续项实现了两个记录。

[最短时间证明](../appendix-peaks/README.zh-CN.md) 表明第十二次回文不可能更早发生。本章确定使 **全部** 输入产生相等关系的输入。 [分离计数论证](../appendix-equality/README.zh-CN.md) 和 [矩阵秩](../appendix-paired/README.zh-CN.md) 使用该分类方法。上述 Lean 定理并未断言生成函数或渐近秩。

## 所需事件

将第一个回文数 `P` 编号为位置 1。它在正时间下等于 `T(n)`，在计时零时等于 `n`。后续的位置在每次达到记录时被强制确定。

| 类型 | 位置 |
|---|---|
| 回文数 | 1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18, 53 |
| 长度增加 | 5, 7, 9, 13, 15, 17, 20, 23, 25, 27, 29, 31, 33, 35, 38, 40, 42, 45, 48, 50, 52 |

正式的 `Strict` 计划从 **之后** `P` 开始，并约束接下来的 52 次加法。在包含设定下，进入 `P` 的步骤是虚拟的。一个实际前像未能增长至 `P` 的情况，也直接由 [单步规则](../appendix-hit/README.zh-CN.md) 以及放置的外层数位 `10001` 得出。一个增长的回文和将同时具有其最外层数位和下一个数位的非零值。

## 强制计划

每个 [前缀模型](../appendix-density/README.zh-CN.md) 的叶节点携带十二个价格。将 `P_0 = 106` 置于位置 1 到 12 处设置根帽的位置。

~~~text
105  103  101  99  95  91  87  85  83  75  71  0.
~~~

对于每一条可能的边 `q → z`，其匹配位为 `M`，增长位为 `D`，检查 `P_{j−M}(z) ≤ P_j(q) + 2`。若等于偶源价格，则要求事件 `(M,D)` 在位置 `1 + P_j(q)/2` 处为指定值。该树有 3,056,688 个深度不超过 18 的叶节点，因此有 6,113,376 条转移。在坐标比较中， 374,849 项为偶源价格下的等式。检查使用每个字节中的七位数据位，第八位用作防借位保护。 [ExactBytes.lean](ExactBytes.lean) 证明了打包捷径的安全性。若无法排除偶等式的情况，则代码会单独检查十二个坐标。

在 53 步内达到十二，使得 0 到 106 之间无余量。为了包含一个起始回文数，需在其数位上施加一条无进位的虚拟边。匹配只能对回文出现次数进行高估。在整个过程中出现相等的情况强制了所显示的时间表，且所有十二个标记都必须是实际的回文。见 [ExactTrack.lean](ExactTrack.lean)。将已验证的时间证书与 [空间证明](../appendix-strip/README.zh-CN.md) 结合，可消除分类中的 `Valid` 前提。

## 从本目录复算

~~~sh
python3 -I -B verify_prices.py --saved
python3 -I -B verify_prices.py --parallel
python3 -I -B verify_exact.py --saved
python3 -I -B build_table.py stage --jobs 4
python3 -I -B verify_exact.py --work stage --use-table
~~~

保持所有兄弟附录及原始证明 ZIP 文件不变。前两条命令使用 Python 独立验证证书，并可选地用两个 C++ 构建版本重建它。第三条命令使用两个内核复算完整的导出证明。最后两条命令在新阶段目录中重建表格，编译其他模块包括空间证明，并运行导出检查。这可能需要数小时。 [价格](prices.json) · [签名](statements.txt) · [审计](formal_audit.json)
