# 二进制交替上界的全部取等模式

[English](binary-patterns.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**★ Tab Ye · LychrelF.** 低侧最小周期为 2，高侧最小周期 $v\ge5$ 为奇数且与 3 互素。从两端向内读。在正整数与其反转数之和中，恰有以下数量的有序词对达到[最大长度 $4v$ 对](binary-ceiling.zh-CN.md)。

```math
N(v)=2^{\lfloor (v+1)/6\rfloor}.
```

输入、嵌入深度和进位的不同选择均不重复计数。从指定的首列算起。 $v=5,7$ 各有两种， $v=11,13$ 各有四种， $v=599,601$ 各有 $2^{100}$ 种。

## 构造全部词对

低侧取 `01` 循环。高侧词中的 $B_1,\ldots,B_k$ 各自独立取 `010101` 或 `101010`，拼成的词连读四次。将两侧同时逐位取反，就得到另一种低侧朝向。若交换两侧，还要同时反向读取。

| $v$ | 高侧词 | 起始进位状态 | 终止进位状态 |
| --- | --- | --- | --- |
| $6k+5$ | `010` $B_1\cdots B_k$ `10` | 3 | 2 |
| $6k+7$ | `1010` $B_1\cdots B_k$ `101` | 2 | 3 |

例如 $v=11$ 时，`01` 对面是 `01001010110` 或 `01010101010`，`10` 对面是它们的补词。下面的代码可直接按序号选取，长周期也无需先生成全部模式。

```python
from scripts.binary_patterns import count, integer, select
v = 599
x, y, p = select(v, count(v) // 3)
word, output = integer(x, y, p, 4*v)
assert output[3:3+v] == y
assert output[::-1][3:5] == x
```

## 为什么不会遗漏

用[状态](binary-marks.zh-CN.md) $S_i=2c_i+d_i$ 表示进位。一旦路径闭合，长度便可任意延伸，在这两类余数下不可能。以第 $i$ 列为起点，取偏移量为 $0,v,2v,3v$ 的四个状态。若 $i$ 为奇数，前两个和后两个各自交换。因此低侧总按 `0101` 排列，四个高侧位相同。

四元组 $(a,b,c,d)$ 的差交替变号，因此 $a-c\equiv d-b\pmod3$ 且 $a-c\not\equiv 0\pmod3$。[转移表](../formal/BitQuads.lean)剩下 22 个与边相连的顶点、24 条边。两个连通分量各由两个六步环组成，同一分量的两个环只共用一个顶点。每绕一圈就读出一种六位选择。

经过 $v$ 列，四元组必须是 $(c,b,e,d)$，其中 $e=S_{4v}$。以共用顶点为零点，按路程模六标号，第一行只能从 `3312` 到 `1322`，第二行只能从 `2213` 到 `1233`。首尾路径给出[表中的固定片段](../formal/BitBlocks.lean)。[拼接证明](../formal/BitSplice.lean)保证每条路径都能连成单一合法的进位序列。若高侧有更小的周期，则最小周期是 $v$ 的真因数，与[有限长度上界](../formal/BitPrimitive.lean)矛盾。

## 在整数中保留两个朝向

实际上，**任意**合法的 $m$ 对二进制路径，都能保持原朝向，放入 $2m+8$ 位的整数且无溢出。在镜像位和序列前添加 $1,0,2c_0$，中央一对取和 $2d_m$。相加结果以 $1,c_0,d_0$ 开始，以 `001` 结束，中间两位是 $d_m,c_m$。即使低侧初始进位为一，[第三对保护位](../formal/BitPlacement.lean)仍可原样保留指定的词。

[Lean](../formal/BitCounting.lean) 用无重复列表清点实际模式。[两个检查器](../results/binary_patterns_lean.json)复核证明。[Python](../scripts/binary_patterns.py) 重建图，核对周期不超过 39 时适用的全部 12 组 C++ 计数，并按两个方向[共检验 536 个整数](../results/binary_patterns.json)。

```sh
python3 scripts/binary_patterns.py
python3 scripts/binary_patterns.py --lean
```
