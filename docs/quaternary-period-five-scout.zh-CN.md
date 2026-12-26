# 四进制 Q 周期 5 的初探（未经认证）

[English](quaternary-period-five-scout.md) · **简体中文** · [专题索引](topics.zh-CN.md)

## 状态

一个独立编译的探索性运行耗尽了用于比较的可达十层 Q 进位乘积。

    radial(Q^10(C)) = (2)^5 radial(C).

它在冻结的两图语言 L_1 之外未发现任何被接受的中心。本次运行是 **不是独立验证的五周期证书**。它未保存完整的图，且新的周期四检查器尚未扩展以重构其图。在 [四周期证明](quaternary-period-four.zh-CN.md) 中确立的定理仍为 L_4=L_1；此处未提出任何 L_5=L_1 定理。

精确的侦察输出为：

    states = 21,453,810
    labelled edges = 25,090,800
    accepted state/center combinations = 144
    accepted state/center combinations outside L_1 = 0

该运行在显式 30,000,000 -状态资源上限之下结束。它耗尽了所有发现的状态，而非在该上限处终止。 `/usr/bin/time` 报告了在此环境中 15.15 秒的 1,630,064 KiB 峰值驻留内存。这些时间数据是观测结果，而非可复现性要求或数学前提。

## 方法与限制

探测器组成十个精确配列的 Q 关系，并携带一个初始仅包含二的五符号比较队列。它还追踪 L_1 的冻结 41 态有限自动机（DFA）。所有 1,024 中 Q 根的选择均被初始化。一个图状态包含十个六比特进位行、该队列以及 DFA 的状态。十个行占用 60 比特，符合源端 64 比特进位表示。

对于每个状态，它检查中心的空位以及从零到三的中心数位。中间算法递归地删除第一层 Q：偶数中心产生一个数位用于剩余堆栈；奇数中心产生一对数位，在通过剩余各层之前，其更新后的中心才会被关闭。这与独立验证的周期四 Python 验证器所采用的相同方向。它并非最终周期四 C++生成器所使用的前向全后缀算法。

本次探索性运行所使用的精确可执行源码被保存为 [scout_quaternary_period_five.cpp](../scripts/scout_quaternary_period_five.cpp)。它属于研究支撑结构，而非通用命令行接口。其下方支持的重现使用周期五及相同的上限。特别是，不得传递周期六或更高的参数：其固定的 64 位打包进位存储无法表示十二个六位数位行。它从特定的临时路径 `/tmp/qperiod_dfa.txt` 读取有限自动机（DFA）。

总体结果是对未来完整五周期证书的一个有用的可行性观察。该图将远大于 1,094,574 -状态四周期证书。任何未来的全宽度断言都必须保留并独立重建完整的可达图，或提供另一种完整证明。本实验未推导出与周期无关的坍缩。

## 复现方法

从仓库根目录运行：

```sh
python3 - <<'PY'
from lychrelf.quaternary_auxiliary_defects import growth_dfa
_, rows, even, odd = growth_dfa()
with open('/tmp/qperiod_dfa.txt', 'w') as stream:
    stream.write(str(len(rows))+'\n')
    for i, row in enumerate(rows):
        mask = int(even[i])+sum(1 << (x+1) for x in odd[i])
        stream.write(' '.join(map(str, row))+' '+str(mask)+'\n')
PY
g++ -O3 -std=c++17 scripts/scout_quaternary_period_five.cpp -o /tmp/qperiod5_scout
/usr/bin/time -f 'elapsed=%e peak_kib=%M' /tmp/qperiod5_scout 5 30000000 > /tmp/qperiod5_scout_result.txt 2> /tmp/qperiod5_scout_log.txt
cat /tmp/qperiod5_scout_result.txt
```

最终的标准输出行是：

    21453810 25090800 144 0

进度记录写入日志。代码返回状态二，并在停止于耗尽之前打印 `CAPPED`。一个受限的运行无法支持语言包含性的结论。即使在此记录的完成运行仍是一个未经认证的侦察员，有待上述独立检查的确认。它并不作出普通的利克瑞尔数存在断言。
