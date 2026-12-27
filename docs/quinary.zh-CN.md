# 一个五进制利克瑞尔数

[English](quinary.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**★ Tab Ye · LychrelF。** 从 **1,589 位起，每一种长度**都有五进制利克瑞尔数。
这些数从初值开始就永不出现回文。[第一个 1,589 位实例](../results/quinary_heads.txt#L1)
经过 69 次反转相加就进入一个形式简单的无穷族。五进制利克瑞尔数最少需要多少位，仍是开放问题。

## 1. 用两行数字核对证明

取[这八个数](../results/quinary_digits.txt)的第一行。从最高位开始读，保留所有末尾的零。
把 1,622 个数字依次切成长度为 623、376、623 的三段 $X,M,Y$。
数字的上标表示重复次数， $T$ 表示通常的五进制反转相加。关键恒等式为

```math
W(k)=X\,4^k M\,0^k Y,\qquad T^{22}(W(k))=W(k+5)\qquad(k\ge0).
```

令 $v_i=T^i(W(0))$，其中 $0\le i<22$。在每个 $v_i$ 的左右两端各数 623 位作切口。
在第 $i$ 相，左切口处插入 $k$ 个 $a_i$，右切口处插入 $k$ 个 $4-a_i$，
得到 $V_i(k)$。把 `0110010101011100010101` 看成循环串，
$a_i$ 是第 $i$ 位的**前一位**的四倍，下标从零起算。因此 $a_0=4$。

```math
T(V_i(k))=V_{i+1}(k)\quad(0\le i<21),\qquad
T(V_{21}(k))=V_0(k+5).
```

**为什么只需代入三次。** 令 $z=5^k$。两段插入的数字分别取值
$a_i(z-1)/4$ 和 $(4-a_i)(z-1)/4$。拼接下一段时，前面的数值乘上一个
固定的五的幂或乘上 $z$。所以原数、反转值和预期的下一项都是关于 $z$ 的至多二次多项式。
末尾的零反转后成为前导零，不改变数值。最后一步的右端只需把 $z$ 换成 $5^5z$。
代入 $k=0,1,2$ 验证相等，就证明了全部 22 个恒等式。

**每一相**最外面的六对对称位中至少有一对不同。它们都在插入区之外，首位也始终非零。
由归纳可知，每一步都是无前导零的正规表示，并且不会成为回文。
对[更短的起点](../results/quinary_heads.txt#L1)直接做 69 次加法，检查沿途无回文且到达 $W(0)$，证明就完成了。

在仓库根目录用 Python 3 运行下面这段代码即可核对。它不依赖搜索程序、证明助手或第三方包。

```python
from pathlib import Path

def step(x):
    n = int(x, 5) + int(x[::-1], 5)
    out = ""
    while n:
        n, d = divmod(n, 5)
        out = str(d) + out
    return out

def digits(name):
    s = Path("results/quinary_" + name + ".txt").read_text().splitlines()[0]
    assert s and s[0] != "0" and set(s) <= set("01234")
    return s

u = digits("heads")
v = [digits("digits")]
assert (len(u), len(v[0])) == (1589, 1622)
for _ in range(69):
    assert u != u[::-1]
    u = step(u)
assert u == v[0]
for _ in range(21):
    v.append(step(v[-1]))

def phase(i, k):
    y = v[i]
    a = 4 * int("0110010101011100010101"[i - 1])
    return y[:623] + str(a)*k + y[623:-623] + str(4-a)*k + y[-623:]

for i, y in enumerate(v):
    assert len(y) > 1246 and y[:6] != y[:-7:-1]
    assert y.endswith("30") == (i == 0)
    for k in range(3):
        assert step(phase(i, k)) == phase((i+1) % 22, k + (5 if i == 21 else 0))
print("OK")
```

## 2. 位数、步数和结论范围

首次达到 1,589 至 1,593 位分别在第 0、1、3、5、7 步。
令 $D=1594+10q+r$，其中 $q\ge0$ 且 $0\le r<10$。
首次达到 $D$ 位的步数是 $22q+t_r$。

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t_r$ | 9 | 11 | 13 | 14 | 17 | 21 | 23 | 24 | 25 | 28 |

例如，这条轨道第 23 步首次达到 1,600 位，第 69 步首次达到 1,622 位。
它的位数 $d(t)$ 对所有 $t\ge7$ 满足 $d(t+22)=d(t)+10$。
这个起始步数不能提前，在 $t=6$ 时增长了 11 位。
把[这两个起点](../results/quinary_heads.txt)按文件顺序记作 $a,b$，则 $b<a$。两条轨道错开一步比较，第一次相同在第 29 和 30 步。第 32 和 33 步都到达[原 1,590 位起点](../results/quinary_span.txt)的第 32 步，故第二个起点到达 $W(0)$ 需要 70 步。
[Lean](../formal/QuinaryHeads.lean)证明了这个共同点，并证明 $a$ 从第 1 步起的位数与[原轨道的位数表](../formal/QuinarySpanTimes.lean)完全一致。对 $b$，首次达到每个大于 1,589 的位数都晚一步。
[1,592 位的另一条轨道](quinary-basin.zh-CN.md)有不同的时间表。

**为什么更大的位数都会出现？** 对任意进制 $b$，取 $b\le 2^k$。
只要一次加法没有增位，首尾数码之和就小于 $b$。它是新数的个位数码，新首位数码至少与它一样大。
因此首尾和至少翻倍。初始首尾和至少为 1，故每 $k+1$ 步至少增一位，而每步至多增一位。
从 $D$ 位的严格利克瑞尔数出发，对所有 $E\ge D$，至多再走 $(k+1)(E-D)$ 步就能得到一个 $E$ 位实例。

若初值允许是回文，[同一证明](../formal/WidthRay.lean)对 $E>D$ 仍成立。
第一次相加后一定得到严格版实例。因此在存在实例的每个进制里，两种定义的最小位数至多相差一位。

在[允许任意多个重复块增长的模型](word-exterior.zh-CN.md)里，**22 是最短返回步数**。
这里的最短只针对反复出现的部分，依赖另行完成的有限排除计算。上面的存在性证明本身不需要这些排除结果。

[轨道计数](quinary-orbits.zh-CN.md)只统计即使走不同步数也不会相遇的轨道。
[前驱计数](quinary-mass.zh-CN.md)允许汇合。仅在 1,589 位，没有前驱的严格实例就超过 $3.50\times10^{545}$ 个。

在正步到达[此前 1,595 位起点第一次相加所得的数](quinary-fibers.zh-CN.md)的正整数恰有 $2^{525}3^{205}5^{153}$ 个。
它们都是 1,595 位的严格利克瑞尔数，只需一步就到达，并且自身没有前驱。

## 3. 复现结果

[69 步和 70 步的证明](../formal/QuinaryHeads.lean)已有[双内核报告](../results/quinary_heads_lean.json)。复现搜索时，从 [1,592 位轨道](quinary-basin.zh-CN.md)的第 30 步出发，倒着指定[每一步是否增位](../results/quinary_heads.json)。程序对每段前缀找到的祖先都做正向加法核验，这里只需要最后两个。

[1,595 位起点](../results/quinary_short.txt)附有 [58 步证明](../formal/QuinaryShort.lean)、[整数复算结果](../results/quinary_short.json)和[双内核报告](../results/quinary_short_lean.json)。
[第一份 Lean 证明](../formal/Quinary.lean)覆盖全部八族。
[另一个 1,611 位的起点](../formal/QuinaryEntrance.lean)利用了[双参数轨道](../formal/QuinaryOrbit.lean)。
[前 23 步](../formal/QuinaryLead.lean)按精确的字串恒等式逐步核验，两个插入参数都可以任取。
[复验记录](../results/quinary_entrance_lean.json)还包括篡改证明后的反向测试。

```sh
python3 -B -I scripts/quinary.py
python3 -B -I scripts/quinary_loop.py
python3 -B -I scripts/quinary_entrance.py
python3 -B -I scripts/quinary_short.py
python3 -B -I scripts/quinary_span.py
python3 -B -I scripts/quinary_heads.py
xmake quinary_entrance
python3 -B -I scripts/quinary_entrance.py --search
python3 -B -I scripts/quinary_short.py --search
python3 -B -I scripts/quinary_span.py --search
python3 -B -I scripts/quinary_heads.py --search
```

给任一 Python 命令加 `--lean` 可重新编译并复验对应证明。
对 1,611 位的参数族，C++ [反向搜索](../scripts/quinary_entrance.cpp)在指定相中固定首尾各 623 位，
按对称位之和求解上一步的中心。Python 独立向前计算每个见证。
这种受限搜索没有排除其他进入轨道的方式。

为了找到更短的实例，同一程序先固定首尾各 615 位。从反向第 18 步起，每步放开一对数码，只保留其和。这不改变这对数码对下一次相加的贡献。对每一种尚待处理的正位宽，至多保留 26,100 种不同的后续选择。这种剪枝可能漏解。[Python](../scripts/quinary_short.py)把每个返回的前驱逐步向前相加，再独立核对。存在性证明只需最终的起点数码和已证明的返回族。
