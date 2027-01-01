# 从第 6,200 万步接入长程计算，降低起始位数

[English](decimal-bridge.md) · **简体中文** · [专题索引](topics.zh-CN.md)

令十进制 $T(x)=x+R_{10}(x)$， $x_t=T^t(196)$。轨道在第 62,000,000 步有 25,662,446 位。从这里读取**完整**的镜像数位和串，允许越过中心。

**结论。** 取任意至少 51,324,892 位的正整数，若最外 25,662,446 个镜像数位和与上面的和串一致，则**随后 38,000,000 次相加**均不产生回文。最后至少有 **18,700,073** 个外侧数位和与 $x_{100000000}$ 相同。中段允许任取，结论从第一次相加开始。

由此，[两亿步保证](decimal-checkpoint.zh-CN.md)可以用于**每个长度 $L\ge25662450$** 的[九步构造](decimal-moment.zh-CN.md)。若直接在一亿步接入，原先的充分位数为 41,388,550。

这里把在 $T$ 下没有正整数前驱的正整数称为**根**。在 25,662,450 位上，至少有 $2.6\times10^{15794460}$ 个根从第零步到第 200,000,000 步都不出现回文。在该位数、该时间范围内的**全部无回文起点**中，有正整数前驱的比例至多为 $10^{-3382904}$。

## 1. 为什么起点可以比受保护的整数短

记 $W=25662446$。对 $d\ge W$，由[分隔副本引理](../formal/SeparatedCopies.lean)得到

```math
T^{62000000}\bigl(196(10^d+1)\bigr)=x_{62000000}(10^d+1).
```

右端两份数位互不重叠，足以容纳全部 $W$ 对外侧数位。逐对相加恰好依次重现单份参照数的完整和串，包括越过中心的部分。[一亿步计算](decimal-guard.zh-CN.md)已覆盖参照数的前 6,200 万步回文检验。从该时刻起只需使用受保护的数位对。

取 $d=L-3-(L\bmod2)$，则 $L\ge25662450$ 同时适用于两种奇偶性。[九步构造](decimal-nine.zh-CN.md)在第九步与双份起点达到同一整数。对整个时间段内无回文的起点，根数和有前驱的比例可由[根数估计](../formal/MomentNine.lean)和[重新接入引理](../formal/SeparatedCheckpoint.lean)估计。这 3,800 万步覆盖第 6,200 万步到第 100,000,000 步的区间，整个论证的终点仍为第 200,000,000 步。

## 2. 重叠区间核对了什么

只有较短的参照数被读过中心。[数位对程序](../scripts/cuda_pairs.cu)用 `--reference` 允许指定深度等于整个参照数的位数。推论覆盖的每个整数仍须至少有初始深度两倍的位数，两端始终互不重叠。与[原保护算法](decimal-guard.zh-CN.md)一样，[CPU 检查器](../scripts/audit_decimal_guard.cpp)对每个切口考虑两种可能的输入进位。短参照数确定切口位置，不能替另一个整数指定进位。

[19 个区段](../results/decimal_bridge.json)各有两百万步，每段的完整记录摘要和端点整数摘要均与[先前的完整计算](../results/decimal_guard_100m.json)相符。独立的[逐位程序](../scripts/cuda_orbit.cu)与数位对程序的输出逐字节一致。CPU 检查了 68,513,149,900 个尾状态。参照数两端的最长初始相等段为 38 对。在一亿步处，已知深度比再核验一亿步所需的 18,500,000 对多 200,073 对。这样，从第 6,200 万步到一亿步的 3,800 万步，再加上接下来的一亿步，就覆盖了余下的 1.38 亿步。

## 3. Lean 核验了哪一步

[Lean 证明](../formal/MomentNine.lean)用 `DecimalMoment.transfers` 表述衔接条件。对**每个**符合要求的输入，3,800 万次相加后的整数要能容纳 18,500,000 对互不重叠的数位，并且这些数位的和要与指定值一致。输入已有至少 51,324,892 位，而反转相加不会减少位数，所以位数足够。数位和条件由进位核验给出。第 6,200 万步的原参照数本身较短，不属于这些输入。

`DecimalMoment.compose_guards` 将两段保证接成 1.38 亿步。`DecimalMoment.at200` 用这个结论估计根数。对 196 本身的结论只用到前一亿步的无回文核验、该处的位数和后一段保证。两个结论分别以相应的有限核验为前提。

## 4. 复现

[调度脚本](../scripts/decimal_bridge.py)从本地文件读取单行完整参照整数。下面编译后的前两条命令用于重新生成该文件，已有文件时可以跳过。完整复算请使用新目录。若生成中断，可在相应生成命令后加 `--resume` 复用已完成的区段。不带参数只会对照旧摘要检查汇总。

```sh
xmake -b cuda_pairs
xmake -b cuda_orbit
xmake -b audit_decimal_guard
build/native/cuda_orbit 196 62000000 > build/orbit62.txt
sed -n 's/^last //p' build/orbit62.txt > build/point62.dec
python3 -I -B scripts/decimal_bridge.py --pairs build/bridge62 --endpoint build/point62.dec
python3 -I -B scripts/decimal_bridge.py --digits build/bridge62 --endpoint build/point62.dec
python3 -I -B scripts/decimal_bridge.py --verify build/bridge62 --endpoint build/point62.dec --jobs 12
```

进位核对和大整数轨道计算属于有限计算。Lean 验证由明确的轨道和保护条件推出结论的过程。这里尚未认证十进制无限无回文轨道。
