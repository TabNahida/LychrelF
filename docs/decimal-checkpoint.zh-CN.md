# 196 的前两亿步

[English](decimal-checkpoint.md) · **简体中文** · [专题索引](topics.zh-CN.md)

令 $x_0=196$， $x_{t+1}=x_t+R_{10}(x_t)$，其中 $R_{10}$ 将十进制数位倒序，不补零。**在 $0\le t\le200000000$ 的范围内，每个 $x_t$ 都不是回文。** 终点有 **82,782,773 位**。这是一项有限计算，196 以后会不会遇到回文仍然未知。

从两端向内比较数位，遇到第一处差异就停止。连续相等的数位对最多有 **43 对**，仅在 $x_{21917038}$ 和 $x_{105958266}$ 处达到，二者的第 44 对都不相等。[前一亿步](../results/decimal_far.json)和[后一亿步](../results/decimal_checkpoint.json)都包含 $x_{100000000}$。它最外两对的和为 18、17，恰好第一对相等。合并统计时只计这个接点一次。

## 1. 换掉中段后还能保证什么

设 $u=x_{100000000}$。从外向内，依次保留 $u$ 的前 $d=18500000$ 个镜像数位和。将每个和任意拆成两个数位，在中间插入任意 $r\ge0$ 位，允许中段以零开头。得到的每个整数本身都不是回文，**随后一亿次相加也都不产生回文**。每一步是否增位、第一对不等数位的位置都与从 $u$ 出发时相同。

一个和 $q$ 有 $\min(q+1,19-q)$ 种有序拆分。和为 18 时两位只能都是 9，和为 17 时两位必不相等。因此，在位数为 $37000000+r$ 时，这个构造给出的起点数恰为

```math
2^{14639480}3^{7233723}5^{3681380}7^{1791013}\,10^r.
```

取空中段，起点数有 11,945,042 位，与[单独核验的拆分总数](../results/decimal_middle_roots.json)一致。[根计数](decimal-middle-roots.zh-CN.md)还对每个固定中段分别给出了有正整数前驱的起点所占比例的上界。有些起点位数更少，但它们的轨道随后会到达由两份参照数分隔排列而成的整数。[第 6,200 万步的检查点](decimal-bridge.zh-CN.md)把这一保证推广到这些起点。

## 2. 核对两段计算及其重叠部分

| 从 196 起的步数 | 十进制位数 | 由最初 $d$ 个和仍可确定的外侧数位对数量 |
|---:|---:|---:|
| 100,000,000 | 41,388,546 | 18,500,000 |
| 150,000,000 | 62,086,375 | 9,338,872 |
| 200,000,000 | 82,782,773 | 179,302 |

[前一亿步](decimal-100m.zh-CN.md)给出完整的十进制整数 $u$。接下来的计算分成 50 段，每段两百万次相加。[数位对程序](../scripts/cuda_pairs.cu)记录进位边界，[逐位程序](../scripts/cuda_orbit.cu)对完整整数做加法并核验这些边界。每段都从上一段的完整输出开始。两套程序的增位记录、命中列表、直方图、每一时刻的首处差异和段末完整整数均逐字节一致。后一亿步共增位 41,394,227 次。

另有一项交叉核对。[早先的 500 段计算](decimal-chain.zh-CN.md)只从 9,250,000 个和起步，并使用较短的参照数。这五千万步中，新旧计算的增位记录和首对不等数位的位置逐步一致。到第 150,000,000 步，旧计算保留的全部 88,240 对数位也逐一吻合。

为覆盖所有中段，[CPU 核验程序](../scripts/audit_decimal_guard.cpp)在每个切口应用[双进位规则](decimal-guard.zh-CN.md)。逐步累计，共有 180,240,956,222 个尾部状态，每个都检查两种可能的输入进位。状态数超过 6,144 时，统一删去每条尾串最内侧的符号，再合并相同前缀，直至不超过上限。段间重启时只保留已知的外侧数位对。这两种操作都可能增加需要考虑的情形。每一步的第一对差异始终落在已确定的范围内。

## 3. 对更晚时刻的约束

取 $U=200000000$。对 196，令 $H(t)$ 为第 1 步到第 $t$ 步的回文次数， $g(t)$ 为从起点累计的增位次数。已知 $H(U)=0$， $g(U)=82782770$。终点最外 37 个镜像数位和给出的[联合势函数值](decimal-trade.zh-CN.md)为 2，[频率势函数值](decimal-frequency.zh-CN.md)为 32。从时刻 $U$ 起应用相应的不等式可得

```math
\begin{aligned}
H(t)+2g(t)&\le t-34434458 &&(t\ge U),\\
254H(t)&\le\max(0,23(t-U)+758) &&(t\ge0).
\end{aligned}
```

其中 $34434458=U-2g(U)-2$， $758=23\cdot32+22$。这两条约束仍允许以后出现回文。[无限步判据](decimal-horizon.zh-CN.md)要求在无界的深度上建立保证。

## 4. 复现

[调度脚本](../scripts/decimal_checkpoint.py)不带参数时只检查公开摘要的内部一致性及其与旧结果的衔接。完整复算需要 CUDA 设备、新的输出目录和数 GB 可用磁盘空间。编译后的前两条命令生成仅含一行十进制数 $u$ 的文件。已有该文件时可以跳过，脚本会核对位数和 SHA-256。

```sh
xmake -b cuda_pairs
xmake -b cuda_orbit
xmake -b audit_decimal_guard
xmake -b reduce_decimal_density
build/native/cuda_orbit 196 100000000 > build/orbit100.txt
sed -n 's/^last //p' build/orbit100.txt > build/point100.dec
python3 -I -B scripts/decimal_checkpoint.py --pairs build/checkpoint200 --endpoint build/point100.dec
python3 -I -B scripts/decimal_checkpoint.py --digits build/checkpoint200 --endpoint build/point100.dec
python3 -I -B scripts/decimal_checkpoint.py --verify build/checkpoint200 --endpoint build/point100.dec --jobs 12
```

生成时可加 `--resume` 复用本地已完成的区段。核验命令读取两组记录和切口，重新执行 CPU 进位核对，并将重建的报告与公开版本比较。仓库只保存摘要和计数，完整记录保留在本地。[Lean 条件定理](../formal/MomentNine.lean) `DecimalMoment.at200` 明列轨道和进位核验所需的数值前提。根数估计见[九步构造](decimal-moment.zh-CN.md)。
