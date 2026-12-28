# 十进制首尾重合的 21145 对精确阈值

[English](decimal-depth.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**★ Tab Ye · LychrelF。** 一个 42340 位整数经过 34 次倒序相加，首尾各 **21144 位**同时重现，中央由 52 位增至 66 位。考察前 47 步中所有重合深度有上界的步数，这是能够达到的最大深度。

另见[前 52 步完整表格](decimal-exterior.zh-CN.md)，其中给出了每种间隔的精确上限，并覆盖首尾重叠的情况。

## 1. 精确表述

设 $T$ 为十进制倒序相加，遇到回文也继续。记 $q_j$ 为从首尾各向内数 $j$ 位所得两数位的和，最外一对取 $j=0$。输入为至少有 $2d$ 位的正整数。固定 $1\le p\le47$ 和 $d\ge21145$，以下三条等价。

1. 存在 $x$ 使 $x$ 与 $T^p(x)$ 的前 $d$ 位、后 $d$ 位分别相等。
2. 存在 $x$ 使所有 $0\le j<d$ 都有 $q_j(x)=q_j(T^p(x))$。
3. $8,11,12$ 中至少一个整除 $p$。

可行步数为 **8、11、12、16、22、24、32、33、36、40、44**，每种都能实现任意长的重合。第 24 步有两种可能的溢出模式。若只考察前 33 步，[原来的精确阈值 435](decimal-ends.zh-CN.md) 仍然成立。

## 2. 为什么门槛不能再降

[具体起点](../results/decimal_21144.txt)的下一对数位由 $(3,0)$ 变成 $(9,9)$，所以两种比较都恰在 21144 对处停止。各步的位数增量如下。

`0101010010101001010001010101001001`

[Lean](../formal/DecimalRecord.lean) 证明 34 步迭代等式及两端的数位串相等。[两个内核](../results/decimal_record_lean.json)均已重放导出的证明。[Python](../scripts/decimal_record.py) 独立检查每一步相加、首个不同的数位对和第 0 至 34 步均无回文。下面的上界依赖有限图计算。

## 3. 分类证明

数位相等蕴含数位和相等。[八步、十二步构造](decimal-ends.zh-CN.md)和[十一步构造](end-recurrence.zh-CN.md)在各自的所有正整数倍步数均能实现任意指定深度的数位重合。所选起点可以依赖深度和步数。由此还无法证明某一条十进制无限轨道永远避开回文。

为证必要性，设 $g$ 为增长一位的步数。最外三对数位和闭合时，[端点界](universal-exterior-growth.zh-CN.md)给出 $2g\le p\le4g$。沿时间顺序用二进制串记录增长情况。最外一对的和 $q$ 在不增位时变成 $2q$ 或 $2q+1$，增位时变成 $1+(q\bmod 10)$。只保留容许数位和之间能走成闭路的串，循环移位视为同一种。[独立计数](../scripts/endpoint_counts.py)在 299 组步数和增位数中给出 **113,398,943** 种串。[此前的计算](../results/decimal_ends.json)覆盖前 33 步的 285297 种。

在第 34 至 47 步，只需另行保留三种串及其循环移位。按步数递增排列，是 `0001` 重复九次、`01` 重复二十次和 `00001110001` 重复四次，对应已有构造的第 36、40、44 步。

对其余每种串，每次向内推进一对。记某一步外侧的高位偏移、低位进位为 $a,c$，内侧相应的量为 $A,C$，该步增长标记为 $e$，输出的高、低数位为 $h,l$。[切口方程](paired-periods.zh-CN.md)为

```math
q+10a=10^e h+A,\qquad q+c=l+10C,\qquad q'=h+l .
```

外边界取 $a=c=0$。要求 $C\in\lbrace 0,1\rbrace$、 $-1\le A<10^e$、首个高位非零，时间上最后的和回到最初的和。[正向](../scripts/decimal_depth.cpp)和[反向](../scripts/audit_decimal_depth.cpp)枚举以相反顺序求解时间分段内的方程，保留路径重数，中间状态不按对称性合并。仅当放宽部分时间约束仍无法再向内推进时才可丢弃一个切口。真实深度为 $D$ 的重合至少保留前 $D-1$ 层。两种筛选的工作量可以不同。

在[新增的 147 组](../results/decimal_depth.json)中，两套搜索分别访问 12,239,965,601 和 9,607,351,084 条路径前缀。除 $(p,g)=(34,14)$ 外最大保留深度为 2785。剩下这一组，两套程序均从 36365 个外层状态出发。第 21144 层不设筛选，统一时间起点后得到相同的 **127 个不同切口**。[Python 复核](../scripts/decimal_depth.py)对每个切口推进全部 19 种可能的初始和，一直保留初始和的标签。无一能再闭合一层。这也排除了连续 21145 对**数位和**的重合。

## 4. 复验

前两条命令核验已存计算和具体算术。第三条用 [Lean 工具链](verified/README.zh-CN.md)复验证明。最后一条重新执行新增部分的搜索。若触及工作量限制，程序中止，相关情形保持未定。

```sh
python3 -B -I scripts/decimal_record.py
python3 -B -I scripts/decimal_depth.py
python3 -B -I scripts/decimal_record.py --lean
xmake -b decimal_depth
xmake -b audit_decimal_depth
xmake -b decimal_depth_wide
xmake -b audit_decimal_depth_wide
python3 -B -I scripts/decimal_depth.py --search --threads 6 --cache build/decimal-depth
```
