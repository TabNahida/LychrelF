# 十进制轨道中，回文能出现多频繁？

[English](decimal-window.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**更新。** [连续取等段的核验](decimal-frequency.zh-CN.md)把长期频率上界从 $1/11$ 降到 $23/254$，并将第 3 节的完整判据推广到 $23b\le254a$。下文给出这项改进所用的基础势函数。

即使遇到回文也继续做反转相加。对任意十进制正整数 $n$，记 $H(n,t)$ 为第 1 步到第 $t$ 步的回文次数，
$H_0(n,t)$ 则再计入第 0 步。几份有限证书给出下列结论，适用于**任意起点位数**。

* **第十三次回文。** 从第 1 步开始检查，第十三次回文至少需要 **106 次相加**。
  连续 105 项中至多有 12 个回文。如果起点也计入，最早时刻的下界为第 105 步。这里尚未证明下界可以达到。
* **出现频率。** 对所有 $t\ge0$ 都有

```math
11H(n,t)\le t+103,\qquad 11H_0(n,t)\le t+104.
```

长期出现频率的上极限至多为 $1/11$。固定该系数后，这两个加法常数都已最优。
10000 在前 18 次相加中，于第 `1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18` 步出现回文。
改从它的第一个输出 10001 出发，计入第零步时，到第 17 步恰有 11 次回文。
取等仅涉及有限步数。

**196。** 直接核对前 10,000 步，没有回文。第 10,000 步得到一个 4,159 位数，
它在[核验表](../results/decimal/density.json)中的势函数值为 25。从该项起使用下文的局部不等式，得到

```math
11H(196,t)+9975\le t\quad(t\ge10000).
```

[更长的核验](decimal-reach.zh-CN.md)排除了前 100,733,743 步。对后续各项使用普遍上界，
得到 $11H(196,t)\le\max(0,t-100733640)$。

所以对每个正数 $t$ 都有 $11H(196,t)<t$。这仍允许将来首次出现回文。196 是否为利克瑞尔数依旧未解决。

## 1. 有限前缀如何覆盖任意位数

从两端分别开始读取，读过**整个**输入串后，各自继续补零。
记位置 $j$ 的两个数码之和为 $q_j$。于是 $1\le q_0\le18$，以后各项满足 $0\le q_j\le18$。
取前 $k$ 个和。对每个可能传入高位区块的进位 $e$，计算

```math
L=\sum_{j=0}^{k-1}q_j10^j,\qquad
R=e+\sum_{j=0}^{k-1}q_j10^{k-1-j},\qquad e\in\{0,1\}.
```

从右向左读 $L$ 最低的 $k$ 位，从左向右读 $R$ 最高的 $k$ 位。
如果 $R$ 产生新首位，原来最靠内的高位就被挤出。逐项相加得到新的数位和前缀 $z$。
若每对数位都相同则记 $M=1$，否则记 $M=0$。
例如对 196，取完整前缀 `7,18,7` 和 $e=0$。低位侧为 `7,8,8`，高位侧为 `8,8,7`，已能排除输出 887 是回文。

低位计算就是模 $10^k$ 取余。在高位侧，其余列的影响只有一个传入进位比特。
这个论证不要求两个区块互不重叠。超过输入的完整位数时，实际传入进位为零，高位区块按额外的十次幂移位。
因此短输入也会沿两条边中的一条前进。实际出现回文必然有 $M=1$。
该模型的形式化算术证明见[早期前缀证明](verified/appendix-density/README.zh-CN.md)。

## 2. 回文出现时刻的下界

对目标次数 $r$ 分别建立前缀树。一个叶子给出今后再出现这么多次回文所需步数的**下界** $d_r$。
若前缀太短，取其子树中的最小值。令 $d_0=0$。对每个叶子的两种进位分别核对

```math
\begin{aligned}
M=1&:\quad d_r(q)\le1+d_{r-1}(z),\\
M=0&:\quad d_r(q)\le1+\max\bigl(d_r(z),d_{r-1}(z)\bigr).
\end{aligned}
```

假定实际轨道能在某个正步数内至少出现 $r$ 次回文。对这个步数归纳。
第一次相加后还需要至少 $r-1$ 次回文。若数位已经不匹配，则还需要全部 $r$ 次。
后一种情况下两个下界同时成立，所以可以取最大值。
这允许前缀检查误报可能的回文，也不要求表中标签单调。零步内无法达到任何正的访问次数。

[核验所得的根节点最小值](../results/decimal/window.json)为
`1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 18, 53, 97`。前十二个值都[已知可以达到](verified/appendix-middle/README.zh-CN.md)。
若窗口第一项本身是回文，可以把它算作一次虚拟输出。
用它自己的数码作数位和序列，进位置零。两侧数码流相同，新的数位和恰好就是该回文的真实对称数位和。
第一个虚拟步骤也满足局部不等式。因此旧证书能处理任意连续 96 项。

更强的观察是，回文的**每一个**对位和都是偶数。在[延伸到 105 项的森林](../results/decimal/window_105.json)中，
只对前缀全为偶数的起始叶子取 $d_{12}$ 的最小值。根节点允许 `2, 4, ..., 18`，深处还允许 `0`。
做完第一次相加就解除限制。两个核查程序都会检查所有非平凡叶子的两种进位，包括含有奇数的叶子。
不加限制的最小值仍是 53，只看全偶前缀时则为 **105**。这里无须假设偶数条件足以判定回文。

若一个区间内有十三次回文，就从其中第一次重新计时。此后还需十二次，至少相隔 105 步，整个区间至少有
106 项。若第一次在第 1 步或之后，第十三次就至少在第 106 步。较小的例子可以看出这个区别。
从回文出发再出现九次回文至少需要 15 步，10001 达到了这个下界。计入起点，对应时刻是
`0, 1, 2, 3, 5, 8, 9, 10, 11, 15`。

## 3. 任意长片段的上界

频率估计只需一棵树，势函数 $P$ 取 0 到 103 的整数值。
若前缀太短，取其子树中的**最大值**。要核对的是

```math
11M+P(z)\le1+P(q).
```

沿真实轨道前进时，换成完整后继的势函数值只可能使左侧减小。每一步实际回文的指示值至多为 $M$。
逐步相加，中间各项的势函数值相消，最后一项非负。这样得到任意一段输出的上界。
若起点为回文，虚拟边多用一步，得到 $H_0$ 的界。

**这一范围内的所有线性界。** 取非负整数 $a,b,c$，满足 $b\le11a$。这里 $b$ 是系数，进制仍为十。
对所有 $n,t$，不等式 $bH(n,t)\le at+c$ 恒成立的充要条件是

```math
4b\le4a+c,\qquad9b\le12a+c,\qquad11b\le18a+c.
```

对 $H_0$，对应的充要条件为

```math
b\le c,\qquad4b\le3a+c,\qquad9b\le11a+c,\qquad11b\le17a+c.
```

必要性由开头的两个例子得出。到第 18 步为止，[小型前缀森林](../results/decimal/demo.json)把次数限制在连接
$(0,0),(4,4),(12,9),(18,11)$ 的折线之下。前十一个根节点的下界逐项满足这些限制，第十二个下界至少为 19。
线性函数在每段上的最大值由端点控制。当 $t\ge18$ 且 $H>11$ 时，使用 $11(H-11)\le t-18$ 和 $b\le11a$。
次数更少时，用最后一个端点即可。若起点是回文，添加一步虚拟输出，把第一段起点改为 $(1,1)$ 再做同样的论证。
其余起点可直接使用普通版本，因为计入起点的条件蕴含普通版本的条件。

## 4. 验证与开销

[搜索程序](../scripts/decimal_density.cpp)把进位信息压入整数并行计算。
独立的[读取程序](../scripts/audit_decimal_window.cpp)使用普通整数乘法和十进制除法。
它会检查完整的分支结构和每条必要不等式。新表由原生程序核验。
存档中的[系数七结论](verified/appendix-seventh/README.zh-CN.md)还具有完整的 Lean 和 Nanoda 复验。

| 证书 | 最大深度 | 叶子数 | 有向检查次数 |
|---|---:|---:|---:|
| 到第 18 步的小型前缀森林 | 2 | 2,826 | 5,268 |
| 早先的 97 步下界 | 23 | 5,727,304,386 | 11,408,789,218 |
| 任意连续 100 项 | 27 | 9,637,736,022 | 19,204,148,146 |
| [任意连续 101 项](../results/decimal/window_101.json) | 27 | 10,661,462,316 | 21,246,618,258 |
| [任意连续 102 项](../results/decimal/window_102.json) | 27 | 11,834,161,776 | 23,587,234,448 |
| [任意连续 103 项](../results/decimal/window_103.json) | 27 | 13,208,228,928 | 26,328,431,250 |
| [任意连续 104 项](../results/decimal/window_104.json) | 27 | 14,795,363,826 | 29,495,069,694 |
| [任意连续 105 项](../results/decimal/window_105.json) | 29 | 16,622,038,944 | 33,140,960,406 |
| 频率 | 25 | 546,893,730 | 1,093,787,460 |

按前序读取时，字节 255 表示分支，根节点有 18 个孩子，其他分支有 19 个。
其余字节是叶子标签。访问时刻的森林按 $r$ 递增的顺序拼接各棵树。
不超过一的标签给出平凡时间下界，读取程序可直接跳过该叶子的两次检查。

[保存的频率证书](../results/decimal/weight11.bin.xz)保留树形和 18,019,792 个可能出现回文处的势函数提示。
零表示省略提示，其余叶子字节为势函数值加一。[解包程序](../scripts/reduce_decimal_density.cpp)沿边传播这些上限。
只有展开后的树通过独立检查，才接受这份证书。也可以从旧表重新执行搜索。

```sh
xmake -j 4 decimal_window decimal_density reduce_decimal_density audit_decimal_window
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --density
```

构建后的第一条命令用 Python 和 C++ 交叉核对一个 2,983 字节的前缀森林，并测试损坏的证书。
下一条展开势函数表，检查每条边。建议预留数 GiB 内存。下面两项大搜索为可选操作。
请使用有数十 GiB 内存的 64 位机器。旧的第十三次回文前缀森林文件约为 6 GB，可在本地重新生成。

```sh
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --rebuild --keep build/density
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --window --keep build/visits
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --forest build/visits/window.bin
```

对于 100 项的结论，[生成器](../scripts/decimal_window.cpp)在本地生成 10,173,165,801 字节的文件。
[调度脚本](../scripts/decimal_hundred.py)总会运行 CPU 检查。可选的 [CUDA 核查程序](../scripts/cuda_window.cu)
按深度展开前缀树，在显卡上计算进位。两次检查逐树给出了完全相同的计数、最小值和深度。
文件摘要用于识别这次计算，单有摘要无法验证结论。

下面第一条命令检查小例子，包括 15 步达到下界的例子。第二条重新生成并检查完整证书。
最后两条需要安装 CUDA 并使用兼容的显卡。

```sh
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --generate build/hundred.bin
xmake -b cuda_window
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --cuda --forest build/hundred.bin
```

从[较早的 100 项报告](../results/decimal/hundred.json)开始，每轮将上一个文件的标签作为初值，再细分各棵树。105 项的森林有 923,446,608 个分支，共 17,545,485,552 字节。每份森林都从头核验，无须依赖前一份的结论。101 至 103 项同时通过了 CPU 和 CUDA 两个读取器。104 和 105 项由独立的 CPU 读取器检查。只用 CPU 复算时，去掉前三条命令的 `--cuda`。

```sh
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 101 --previous build/hundred.bin --generate build/window_101.bin --cuda
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 102 --previous build/window_101.bin --generate build/window_102.bin --cuda
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 103 --previous build/window_102.bin --generate build/window_103.bin --cuda
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 104 --previous build/window_103.bin --generate build/window_104.bin
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 105 --previous build/window_104.bin --generate build/window_105.bin
```
