# 哪些补零轨道从回文出发？

[English](pal-shift.md) · **简体中文** · [专题索引](topics.zh-CN.md)

设 $b\ge2$、 $x>0$ 且 $T_b^j(x)=bx$。第零步是否为回文有一个精确判据。

```math
x=R_b(x)\quad\Longleftrightarrow\quad b=2^j .
```

这里 $R_b$ 表示不补零的数位反转。当 $b=2^j$ 时，全部解恰好是只含 0 和 1 的回文串。计入起点的前 $j$ 项全是回文，再相加一次就补零。长度为 $D$ 的起点恰有 $2^{\lfloor(D-1)/2\rfloor}$ 个。

例如在八进制里，`1001` 依次变成 `2002`、`4004`、`10010`。如果把**补零所需的步数**增加一步，结论就完全不同。同样在八进制中，若 $T_8^4(x)=8x$，则[从起点起永不回文](shift-certificate.zh-CN.md)。

## 证明

令 $m=2^{j-1}$。只有最后一次相加溢出。如果起点是回文，首尾数位必定都是 1。[最外列方程](shift-rigidity.zh-CN.md)给出 $b=2m+A$。第二高位至多为一，因此若有第二对数位，其初始和为 0 或 2。此前低端没有进位传入。直到第 $j-1$ 次相加，第 $i+1$ 次相加前的数位和小于 $3\cdot2^i$，因为下一次的和至多是前一次的两倍加一。即使再加上传入的高端进位，仍小于进制。因此高端进位编码 $A$ 为零。若只有一位，没有第二对数位，结论也相同。

反过来，设 $b=2m$，从两端同时读数。起初，最后一步之前的外部进位编码全为零。对最后一次相加，高端传出进位等于当前高位 $h$，低端传入进位等于上一个低位。这些性质逐对保持。

具体地，设低位为 $l$，最后一步前传入这一对高端的进位编码为 $C$。两个外部编码均为零时，低端在此前各步无法传出进位。于是最后一次相加前的数位和为 $m(h+l)+C$，其中 $0\le C<m$。最终低位输出与传入的比特相同，高位输出又必须符合进位 $h$，所以这个和只能为 $bh$。于是 $l=h\le1$ 且 $C=0$。最终高位输出也就等于从内侧传入的进位，归纳完成。充分性可以直接看出，0 和 1 直到最后一次相加之前都在原位翻倍。参见 [Lean 定理](../formal/PalShift.lean)。

## 起点回文与途中回文

起点不是回文，补零之前仍可能经过回文。下面是十七进制的例子，等式中的数值以十进制写出，第一步的五个数位为 $[4,9,6,9,4]$。

```math
84544\longrightarrow380192\longrightarrow760384
\longrightarrow1437248=17\cdot84544.
```

## 复验

[原生扫描](../scripts/one_shift.cpp)覆盖 3 至 32 进制以及 63 和 127 进制，逐个检查所有满足 $b^D\le2^{28}$ 的完整位宽中的正整数。每次试验在首次增宽时结束，因为末位补零必然伴随该步溢出。[结果表](../results/one_shift.json)在 3,255,402,159 个起点中记录了 612 个解。[Python](../scripts/one_shift.py)重算整数轨道，独立枚举编码，并逐进制核查适用的分类。

[证明报告](../results/one_shift_lean.json)还覆盖[最早回文时刻](one-shift.zh-CN.md)、[持续步数](shift-duration.zh-CN.md)及[梅森进制分类](mersenne-shifts.zh-CN.md)。最后一条命令会编译证明，再运行 Lean 与 Nanoda，包含篡改证明后的拒绝测试。

```sh
xmake -b one_shift
python3 scripts/one_shift.py
python3 scripts/one_shift.py --native build/native/one_shift --workers 3
python3 scripts/one_shift.py --lean
```
