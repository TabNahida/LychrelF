# 单段增长模型中位数的严格增长

[English](README.md) · **简体中文** · [专题索引](../../topics.zh-CN.md)

[研究导航](../../README.zh-CN.md) · [全部附录](../README.zh-CN.md#成果索引) · [复算前先还原证明包](../README.zh-CN.md#还原可运行的副本)

对于每一个十进制 [固定端返回](../appendix-decimal/README.zh-CN.md)，其周期为 $p$ 且总数位增长为 $g$，
```math
p < 4g .
```

Lean 的结果 [`FourPhase.Shape.strict`](DecimalStrict.lean) 对周期或位数不加限制。 [轨道附录](../appendix-orbit/README.zh-CN.md) 给出了互补不等式 $2g\le p$。以下的严格性特指返回模型。

## 为什么图是充分的

假设 $p=4g$。外部相位模式必须重复 0001，其中 1 表示溢出。中间数位在每次相加时按模 9 乘以 2 进行进位。经过四步后，这相当于乘以 7。 [早期阻塞](../appendix-decimal/DecimalObstruction.lean) 消除了该四步映射中的固定数位 3 和 6。剩余的两个循环为 $(1,7,4)$ 和 $(8,2,5)$。 [十进制双进制](DecimalDual.lean) 通过取数位补码、进位以及调整后的延迟数位来交换这两个循环。 [十进制行走](DecimalWalk.lean) 对这一简化过程进行形式化。

一个 [有限图](DecimalGraph.lean) 表示可能的双无限切标签序列。我们的证书包含 746 个顶点和 5,320 弧。顶点 172、237、720 上的三角形携带三个起始标签 960、655、252。我们验证两个断言。

* 每当当前标签出现在图行走中时，任意一层前驱也出现在图行走中。
* 既不能出现外标 128，也不能出现其补码 1279 在一条路径上的连续两次。存在三条独立的带外标签的弧。孤立的出现无法实现恒定的外标签序列。

对于第一个断言，每个图顶点为 19 种可能的相反数位和存储一个 12 位标签。标签低于 1024 表示一个投影图顶点。较大的标签证明删除。偶数删除标签需要其右侧存在一个严格更小的偶数删除标签。奇数删除标签需要其左侧存在一个严格更小的奇数删除标签。这两种下降情况在双向路径上均不可能发生。对于两个存活的标签，必须在图中存在一条具有所需新标签的投影弧。有限检查覆盖了每条弧的每一个逆局部转移。

对这个闭包进行迭代，从三角形开始，可覆盖任意多层。若存在有限终点，则必须到达常数外层。这证明了矛盾。

## 构造与审计

[C++20 搜索](decimal_graph.cpp) 通过连续的局部转移关系乘积以及死端的删除来构建图。在十二层之后，下一个修剪乘积通过舍弃最老的数位和而保留相位进行投影。 [certificate.txt](certificate.txt) 中的投影与下降标签使得闭包可以独立地进行验证。该证明直接使用这些验证，而不从计数相等性推导出稳定性。

[Python 验证器](verify_graph.py) 比较 GCC 和 Clang 的构建结果，通过逆向算术检查 26,720 的局部转移，重新计算各层，验证证书并测试受损情况。 [十进制图表](DecimalChart.lean) 存储有限数据。 [十进制边界](DecimalBound.lean) 将图划分为 64 部分与 `decide +kernel` 一起进行检查。图的搜索无权引入定理。

~~~sh
python3 -I -B appendix-strict/verify_graph.py
python3 -I -B appendix-strict/verify_strict.py --saved
python3 -I -B appendix-strict/verify_strict.py
~~~

[图审计](graph.json) · [签名](statements.txt) · [14 个结果](formal_audit.json) · [源复算](../strict-source.log) · [保存复算](../strict-saved.log)
