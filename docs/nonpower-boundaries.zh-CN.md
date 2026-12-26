# 越过 2 的幂边界后的精确延续

[English](nonpower-boundaries.md) · **简体中文** · [专题索引](topics.zh-CN.md)

本笔记将 [二的幂构造](power-of-two-family.zh-CN.md) 中的代数推广到任意进制。它精确地确定了当重复加倍超过所需进位边界时会发生什么。这种超限具有一个显式的标准数位串和一个精确的下一步公式；它并非未定义或失败的加法。在 6、10 和 12 进制中，再进行一步后仍存在两个增长的连续段，且核心部分更大。

这些是有限步的恒等式，而非新的利克瑞尔证书。特别是，原家族中的某些成员在这些进制中会达到回文数。本文不声称具有数学上的新颖性。

## 1. 记号

固定一个整数进制 $b\ge2$, $k\ge2$, $q=b^k$, $C=b+1$。所有数位串均以最高位数字在前；数位串上的指数表示重复。下述符号的含义与二进制说明中的相同：

```math
\begin{aligned}
A_k&=C(b^3q^2-bq),&D_k&=C(b^4q^2-bq),\\
X&=C(b^3q^2-bCq+1),&E&=C(b^3q-b),\\
J&=b(b^2-1)q,\\
Y&=C(b^4q^2-b(b^2+1)q+1),&F&=C(b^4q-b).
\end{aligned}
```

$`A_k,D_k`$ 的标准数位串在每种进制中均保持有效：

```math
A_k=10(b-1)^k[b-2,b-1]0^{k+1},\qquad
D_k=10(b-1)^{k+1}[b-2,b-1]0^{k+1}.
```

写 $R_b$ 表示数值数位反转，写 $`T_b(n)=n+R_b(n)`$。基本恒等式 $`T_b(A_k)=X+E`$ 和 $`T_b(D_k)=Y+F`$ 不需要进制为二的幂。

## 2. 对整个 P 范围进行归一化

对于每一个整数 $1\le t\le b-1$，定义

```math
e=\left\lfloor\frac{2t}{b}\right\rfloor\in\{0,1\}.
```

定义标准数位串

```math
\widehat P_{k,t}=[t,t]0^{k-1}
[b-t-e,\ b-1-2t+be,\ b-1-t]
(b-1)^{k-1}[t-1,t]. \qquad\text{(1)}
```

(1) 中的所有数位属于 $`\{0,\ldots,b-1\}`$。对于 $e=0$，这是原始的 P 数位串。对于 $e=1$，从第一个中心数位借一位单位会替代临时的带符号三元组。

```math
[b-t,b-1-2t,b-1-t]
```

通过(1)中的有效三元组。借位不会改变其整数值。反转会使其值发生变化 $e(b^2-1)$：中间数位增加 $be$ 贡献 $b^2e$，原始首位数位减少 $e$ 在反转后贡献 $-e$。反转后的完整数位串中剩余后缀的宽度为 $k+1$，给出乘数 $bq$。因此

```math
\widehat P_{k,t}=tX+E,\qquad
R_b(\widehat P_{k,t})=tX+eJ. \qquad\text{(2)}
```

这包括当 $b$ 为偶数时的 $`H_k=\widehat P_{k,b/2}`$。使用 $bX+E+J=D_k$，精确的转移是

```math
T_b(\widehat P_{k,t})=
\begin{cases}
\widehat P_{k,2t},&2t<b,\\
D_k+(2t-b)X,&2t\ge b.
\end{cases} \qquad\text{(3)}
```

每一个数位串（1）都是非回文的：其第二数位是 $t$，而其倒数第二数位是 $t-1$。公式（3）区分了精确边界 $2t=b$ 与超量部分 $`2t>b`$。

## 3. P 超调的一个标准数位串

对于 $1\le u\le b-2$，定义

```math
W_{k,u}=D_k+uX,\qquad
f=\left\lfloor\frac{2u+1}{b}\right\rfloor\in\{0,1\}.
```

然后

```math
\boxed{
W_{k,u}=[1,u+1,u-1](b-1)^{k-1}
[b-1-u-f,\ b-2-2u+bf,\ b-1-u]
0^{k-1}[u,u].} \qquad\text{(4)}
```

$u=0$ 的情况是 $D_k$，必须单独处理：将零代入 (4) 会使得初始三元组中出现负数数位。

### 新中心三元的推导

展开多项式得

```math
W_{k,u}=Cb^3(b+u)q^2-Cb(1+uC)q+uC. \qquad\text{(5)}
```

初始三元组 $`[1,u+1,u-1]`$ 的值为 $C(b+u)-1$。附加最大数位段，一个未知的三位数中间块，其值为 $M$，零数位段，以及 $`[u,u]`$，得到

```math
Cb^3(b+u)q^2+bq(M-b^3)+uC.
```

与（5）的比较需要

```math
M=b^3-C-uC^2
  =b^3-ub^2-(2u+1)b-(u+1). \qquad\text{(6)}
```

借一位以归一化最后一位得到 $b-1-u$，并留下中间系数 $-2u-2$。这需要 $1+f$ 次进一步借位，因为 $\lceil(2u+2)/b\rceil=1+f$。所得数字恰好是（4）中的中心三元组。其第一位非负，包括 $u=b-2$；中间数字是 $b-2-2u$ 模 $b$ 的余数。对 $u$ 的限制使整个数位串成为标准形式。

### 再一步精确计算

中心三元组的第一个和最后一个数位的差为 $-f$。因此其反转值为

```math
M^{\mathrm{rev}}=M+f(b^2-1). \qquad\text{(7)}
```

反转的完整数位串以 $`[u,u]`$ 开始，接着是零段，反转的三元组，最大数位段，以及 $`[u-1,u+1,1]`$。书写 $s=b^{k-1}=q/b$，其值为

```math
\begin{aligned}
R_b(W_{k,u})
&=uCs^2b^6+(M^{\mathrm{rev}}+1)sb^3-b^3
 +(u-1)b^2+(u+1)b+1\\
&=uCb^4q^2+
 \bigl((b+f)(b^2-1)-uC^2\bigr)b^2q
 +C\bigl(ub-(b^2-1)\bigr).
\end{aligned}
\qquad\text{(8)}
```

将（5）和（8）相加可得超调之后的一个精确延续：

```math
\boxed{
\begin{aligned}
T_b(W_{k,u})={}&Cb^3(b+uC)q^2\\
&+\bigl[-Cb-uC^3b+b^2(b+f)(b^2-1)\bigr]q\\
&+C^2\bigl(u-(b-1)\bigr).
\end{aligned}} \qquad\text{(9)}
```

没有假设（9）中的三个系数本身是数位。在进行另一次反转之前，多项式必须先被归一化。对未归一化的系数应用反转规则是无效的。

## 4. Q 边界具有其自身的精确延拓

原词串

```math
Q_{k,t}=[t,t]0^{k-1}[b-t](b-1-t)^3(b-1)^{k-1}[t-1,t]
```

是 $1\le t\le b-1$ 全范围内的标准形式，无需中央借位。其已有的代数结构在该范围内依然有效：

```math
Q_{k,t}=tY+F,\qquad R_b(Q_{k,t})=tY.
```

自从 $bY+F=A_{k+1}$，

```math
T_b(Q_{k,t})=
\begin{cases}
Q_{k,2t},&2t<b,\\
A_{k+1}+(2t-b)Y,&2t\ge b.
\end{cases} \qquad\text{(10)}
```

对于 $1\le u\le b-2$，令 $`Z_{k,u}=A_{k+1}+uY`$。其标准数位串是

```math
\boxed{
Z_{k,u}=[1,u+1,u-1](b-1)^{k-1}
[b-u-1,\ b-u-2,\ b-u-2,\ b-u]
0^{k-1}[u,u].} \qquad\text{(11)}
```

中心块的值为

```math
N=b^4-C\bigl(b+u(b^2+1)\bigr).
```

为了归一化，从右到左写入 $N=b^4-ub^3-(u+1)b^2-(u+1)b-u$，然后向左借位。最后一位变为 $b-u$，接下来的两位变为 $b-u-2$，最前面的一位变为 $b-u-1$。所有情况对 $1\le u\le b-2$ 都有效。其反转的值为 $N+b^3-1$，因为首尾数字相差一，中间两位相等。与（8）中的相同拼接计算得到

```math
R_b(Z_{k,u})=uCb^5q^2+
 Cb^2\bigl(b^3-b-u(b^2+1)\bigr)q
 +C\bigl(ub-(b^2-1)\bigr), \qquad\text{(12)}
```

```math
\begin{aligned}
T_b(Z_{k,u})={}&Cb^4(b+uC)q^2\\
&+C\bigl(b^5-b^3-b^2-ubC(b^2+1)\bigr)q\\
&+C^2\bigl(u-(b-1)\bigr).
\end{aligned}
\qquad\text{(13)}
```

这些公式描述了当一个非幂次基达到 D 相时会发生的情况；它们并不断言其原始 A 轨道会到达 D。

## 5. 什么被阻塞了，什么仍然可能

设 $m=\lceil\log_2 b\rceil$。从 $A_k$ 开始，相继的参数是 $1,2,4,\ldots,2^{m-1}$。第一个边界后继是

```math
T_b^{m+1}(A_k)=
\begin{cases}
D_k,&b=2^m,\\
W_{k,\,2^m-b},&b<2^m.
\end{cases} \qquad\text{(14)}
```

因此，原始的加倍并重置机制恰好在进制为 2 的幂时关闭。对于其他所有的进制， $u=2^m-b$ 位于 $`\{1,\ldots,b-2\}`$ 中。

每一个 W 和 Z 数位串都是非回文的。如果 $u\ne1$，则其首位与末位数字不同；如果 $u=1$，则其第二位数字为二，其倒数第二位数字为一。此外，无论运行参数如何，这两个数位串都不属于任何原始的 A、D、P、H 或 Q 阶段：

- A 和 D 以零结尾，而 W 和 Z 以 $`u>0`$ 结尾。
- P、H 和 Q 具有相同的前两位数字，而 W 和 Z 以 $`[1,u+1]`$ 开头。

这是对该特定模板集合内部闭合性的精确障碍。它不是阻止添加新模板、在更多步骤后返回旧集合、构建不同族，或在这些进制中证明一个利克瑞尔数的障碍。

### 基 6、基 10 和基 12 中更宽核心的显式延续

将（9）式代入可得对每一个 $k\ge2$ 成立的以下恒等式。最后一列的条目是所指进制下的数位串；在 12 进制中， `A` 和 `B` 表示数字十和十一。

| 进制 | $u$ | $f$ | $`T_b(W_{k,u})`$，作为 $q=b^k$ 的多项式 | 标准数位串 |
| --- | --- | --- | --- | --- |
| 6 | 2 | 0 | $30240q^2+3402q-147$ | $`352\,0^{k-2}\,2342\,5^{k-2}\,153`$ |
| 10 | 6 | 1 | $836000q^2+28930q-363$ | $`836\,0^{k-2}\,2892\,9^{k-2}\,637`$ |
| 12 | 4 | 0 | $1437696q^2+141492q-1183$ | $`594\,0^{k-2}\,69A6\,B^{k-2}\,395`$ |

这里的多项式系数是普通的十进制整数。对于直接推导数位串而言，一个值为 $L$、宽度为三的前缀，一个值为 $M$、宽度为四的中间块，以及一个值为 $V$、宽度为三的后缀满足

```math
\mathrm{value}\bigl(L\,0^{k-2}\,M\,(b-1)^{k-2}\,V\bigr)
=Lb^3q^2+(M+1)bq+V-b^3. \qquad\text{(15)}
```

它们在三行中的值分别为，

```math
(L,M,V)=(140,566,69),\quad(836,2892,637),\quad(832,11790,545).
```

将(15)式代入可重现表中每一个系数。这三个数位串均非回文：十进制数位串的两端不相等； 6 进制 和 12 进制 数位串的第三位与倒数第三位不相等。 $k=2$ 中的空连续段不会引起问题。

这是一种有用的新状态描述：越过边界并不会立即破坏两个增长的连续段。中间的固定部分从三位数增长到四位数，两端继续增长，而自由段的长度为 $k-2$。任何提出的无限证明必须控制这些固定部分后续的增长。在推导更长前缀的同时，也提高所需的最小 $k$，并不能证明任何一个固定的起点永远避免形成回文数。

## 6. 有限反例于一个朴素的全进制扩展

以下完整的轨道使用与已证明的 2 的幂家族相同的 $A_k$ 起点。每个轨道在其指定的最后一行达到首个回文数。所有条目均以各自列的进制表示。

| 步数 | 6 进制， $k=3$ | 10 进制， $k=2$ | 12 进制， $k=2$ |
| --- | --- | --- | --- |
| 0 | `10555450000` | `109989000` | `10BBAB000` |
| 1 | `11005345501` | `110978901` | `110B9AB01` |
| 2 | `22004135512` | `220857912` | `220A79B12` |
| 3 | `44001315534` | `440615934` | `440837B34` |
| 4 | `131553030022` | `880131978` | `880373B78` |
| 5 | `352023425153` | `1759263066` | `153B727044` |
| 6 | `1143552145450` | `8362892637` | `59469A6395` |
| 7 | `2133405143301` | `15725875275` | `B68188086A` |
| 8 | `3211224231013` | `72983728026` | `1A142542519` |
| 9 | `10312552452140` | `135066466953` | **`AB666A666BA`** |
| 10 | `14442422413441` | `494731127484` |  |
| 11 | `33314245242322` | `979452264978` |  |
| 12 | `100042543524055` | `1858914519957` |  |
| 13 | `1050512333204100` | `9458068718538` |  |
| 14 | `1104540105355001` | `17816247327087` |  |
| 15 | `2114515120253012` | `95888621588958` |  |
| 16 | `4222435335451124` | `181877134277817` |  |
| 17 | `12434425115233352` | `900649566055998` |  |
| 18 | `42212120312121213` | `1800200232002007` |  |
| 19 | `113424242014242441` | **`8802202552022088`** |  |
| 20 | `302111052301111152` |  |  |
| 21 | **`553222155551222355`** |  |  |

这三个终止轨道驳斥了“每个 $A_k$ 在任意偶进制下都是利克瑞尔数”的说法。它们对同一进制中其他 $k$ 值的情况没有任何决定性说明。

在 2026 到 10-19 的探索性运行中，对 $2\le k\le8$ 至第 300 次加法进行了检查，首次遇到回文数时停止。首次命中步骤列表为：

| 进制 | 首个回文步长 for $k=2,3,4,5,6,7,8$ |
| --- | --- |
| 3 | `6, 6, —, —, —, —, —` |
| 5 | `—, —, —, —, —, —, —` |
| 6 | `—, 21, —, —, —, —, —` |
| 7 | `9, —, —, —, —, —, —` |
| 10 | `19, —, —, —, —, —, —` |
| 12 | `9, —, —, —, —, —, —` |
| 14 | `—, —, —, —, —, —, —` |
| 18 | `—, 18, —, —, —, —, —` |

一条短横仅表示在第零步到第 300 步之间未发现回文数，并不表示这是一个无限步的断言。

## 7. 可复现的算术校验

以下命令检查 (1)～(13) 的数位范围及其声明的非回文性，适用于进制 2 至 64 的每一个进制，以及每一个可接受的 $t,u$ 和 $`k\in\{2,3,5\}`$。该命令测试了 23,814 参数情况： 6,048 的 P 类情况、 6,048 的 Q 类情况、 5,859 的 W 类情况，以及 5,859 的 Z 类情况。在使用前已检查了 `lychrelf.core` 的来源；其加法过程按数位逐位进行，并显式处理进位。下述独立的 `rev` 函数通过数位的位值来评估反转后的数位。

这些有限的验证支持了这些公式；前面的代数推导确立了它们在所有允许参数下的有效性。

```bash
python3 - <<'PY'
from lychrelf.core import digits_from_int, int_from_digits, reverse_add

def value(word, b):
    assert word[0] and all(0 <= digit < b for digit in word)
    return int_from_digits(tuple(word[::-1]), b)

def rev(n, b):
    result = 0
    for digit in digits_from_int(n, b):
        result = result * b + digit
    return result

counts = dict(P=0, Q=0, W=0, Z=0)
for b in range(2, 65):
    for k in (2, 3, 5):
        q, C = b**k, b+1
        X = C*(b**3*q*q-b*C*q+1)
        E, J = C*(b**3*q-b), b*(b*b-1)*q
        Y = C*(b**4*q*q-b*(b*b+1)*q+1)
        F = C*(b**4*q-b)
        D, Ap = C*(b**4*q*q-b*q), C*(b**5*q*q-b*b*q)
        for t in range(1, b):
            e = 2*t//b
            P = ([t,t]+[0]*(k-1)
                 +[b-t-e,b-1-2*t+b*e,b-1-t]
                 +[b-1]*(k-1)+[t-1,t])
            p = value(P, b)
            assert p == t*X+E and rev(p,b) == t*X+e*J
            target = 2*t*X+E if not e else D+(2*t-b)*X
            assert int_from_digits(reverse_add(P[::-1],b).result,b) == target
            assert P != P[::-1]
            counts['P'] += 1
            Q = ([t,t]+[0]*(k-1)+[b-t]+[b-1-t]*3
                 +[b-1]*(k-1)+[t-1,t])
            z = value(Q,b)
            assert z == t*Y+F and rev(z,b) == t*Y
            assert int_from_digits(reverse_add(Q[::-1],b).result,b) == 2*t*Y+F
            assert Q != Q[::-1]
            counts['Q'] += 1
        for u in range(1,b-1):
            f = (2*u+1)//b
            W = ([1,u+1,u-1]+[b-1]*(k-1)
                 +[b-1-u-f,b-2-2*u+b*f,b-1-u]
                 +[0]*(k-1)+[u,u])
            w = value(W,b)
            assert w == D+u*X
            rw = (u*C*b**4*q*q
                  +((b+f)*(b*b-1)-u*C*C)*b*b*q
                  +C*(u*b-(b*b-1)))
            assert rev(w,b) == rw
            tw = (C*b**3*(b+u*C)*q*q
                  +(-C*b-u*C**3*b+b*b*(b+f)*(b*b-1))*q
                  +C*C*(u-(b-1)))
            assert w+rw == tw and W != W[::-1]
            counts['W'] += 1
            Z = ([1,u+1,u-1]+[b-1]*(k-1)
                 +[b-u-1,b-u-2,b-u-2,b-u]+[0]*(k-1)+[u,u])
            z = value(Z,b)
            assert z == Ap+u*Y
            rz = (u*C*b**5*q*q+C*b*b*(b**3-b-u*(b*b+1))*q
                  +C*(u*b-(b*b-1)))
            assert rev(z,b) == rz
            tz = (C*b**4*(b+u*C)*q*q
                  +C*(b**5-b**3-b*b-u*b*C*(b*b+1))*q
                  +C*C*(u-(b-1)))
            assert z+rz == tz and Z != Z[::-1]
            counts['Z'] += 1
print(counts, 'total:', sum(counts.values()))
PY
```

有限轨迹表和探索性首次命中表可以使用以下命令重新生成。将 `bases` 设置为 `(6, 10, 12)`，将 `lengths` 设置为 `(2, 3)`，并取消注释标记行以打印完整路径。

```bash
python3 - <<'PY'
from lychrelf.core import digits_from_int, int_from_digits, reverse_add, format_digits

bases = (3, 5, 6, 7, 10, 12, 14, 18)
lengths = range(2, 9)
for b in bases:
    results = []
    for k in lengths:
        n = (b+1)*(b**(2*k+3)-b**(k+1))
        hit = None
        for step in range(301):
            digits = digits_from_int(n,b)
            # print(b, k, step, format_digits(digits,b))
            if digits == digits[::-1]:
                hit = step
                break
            if step < 300:
                n = int_from_digits(reverse_add(digits,b).result,b)
        results.append(hit)
    print(b, results)
PY
```

## 8. 下一个证明义务

显式的 W 和 Z 状态，以及三个更宽核心的后继词，为一个更大的符号转移系统提供了起点。一个有用的后续结果将是识别一组有限的核心集合，并证明其运行长度更新，使得该集合在保持所有运行有效且所有词非回文的前提下闭合。如果核心集合持续增长，则还需要另一个不变量。既不存在一条长的有限路径，也不存在一条可无限延伸的路径（每种长度对应不同的起点），足以满足要求。

## 9. 任意核心两步恒等式

前述分析将中央核心固定于 $`[b-2,b-1]`$。对于任意有限核心，也存在一个精确的两步恒等式，这进一步说明了二进制值得单独处理。

### 域与首次步归一化

固定 $b\ge2$， $k\ge2$，以及一个宽度 $\ell\ge1$。设定 $B=b^\ell$， $q=b^k$，和 $C=b+1$。令 W 为一个恰好包含 $\ell$ 个数位且以 $b-1$ 结尾的数位串。允许前导零 **在 W 内部**。记 $w$ 为其数值，记 $r$ 为其在相同固定宽度下的反转数位串的数值。因此

```math
0\le w<B,\qquad w\equiv b-1\pmod b,\qquad
\frac{(b-1)B}{b}\le r\le B-1.
```

定义

```math
\mathcal A_{k,W}=10(b-1)^kW0^{k+1},\qquad
c=w-B+b(r+1).
```

基本数位界限给出

```math
(b-2)B+2b-1\le c\le bB-1. \qquad\text{(16)}
```

对于下界，使用 $w\ge b-1$ 和 $r\ge(b-1)B/b$；对于上界使用 $w,r\le B-1$。特别地， $`1\le c<bB`$，因此在需要时通过添加前导零进行填充， $bc-1$ 具有宽度为 $\ell+2$ 的有效表示。

将核心附加到前缀后，再附加零，得到

```math
\mathcal A_{k,W}=((Cq-1)B+w)bq
                =bBCq^2+b(w-B)q. \qquad\text{(17)}
```

逆序地，最终的零在数值上消失。剩下的数位串是 W 的反转，然后是 $(b-1)^k$，接着是 `01`。因此

```math
R_b(\mathcal A_{k,W})=(rq+q-1)b^2+1
                     =b^2(r+1)q-(b^2-1).
```

将这些方程相加可证明

```math
\boxed{T_b(\mathcal A_{k,W})=bBCq^2+bcq-(b^2-1).} \qquad\text{(18)}
```

设 V 是长度为 $\ell+2$ 的固定宽度数位串，其值为 $bc-1$。在 (18) 中的规范完整数位串为

```math
\mathcal H_{k,W}=11\,0^{k-1}\,V\,(b-1)^{k-2}\,01. \qquad\text{(19)}
```

确实，连接这些块得到

```math
\left[
 \left(C\frac qb\,b^2B+(bc-1)\right)\frac q{b^2}
 +\left(\frac q{b^2}-1\right)
\right]b^2+1
=bBCq^2+bcq-(b^2-1).
```

所有连续段的长度均为非负数，包括当 $k=2$ 时的空最大数位连续段。整个数位串从 `11` 开始，无论 V 中是否存在前导零，因此是规范的。它不是回文数，因为其第二数位为一，其倒数第二数位为零。

### 反转归一化的第一步

设

```math
v=\mathrm{rev}_{\ell+2}(bc-1),
```

其中下标要求反转 **全部** $\ell+2$ 的数位，包括前导零。将 (19) 反转得到数位串

```math
10\,(b-1)^{k-2}\,\mathrm{rev}(V)\,0^{k-1}\,11.
```

初始的 `10` 后接最大数位段具有值 $b(q/b^2)+(q/b^2-1)=Cq/b^2-1$。因此完整的反转为

```math
\begin{aligned}
R_b(\mathcal H_{k,W})
&=\left[\left(C\frac q{b^2}-1\right)b^2B+v\right]
   \frac qb\,b^2+C\\
&=bBCq^2+b(v-b^2B)q+C.
\end{aligned} \qquad\text{(20)}
```

将 (18) 和 (20) 结合可证明任意核恒等式

```math
\boxed{
T_b^2(\mathcal A_{k,W})
=2bBCq^2+b(c+v-b^2B)q-(b-2)(b+1).
} \qquad\text{(21)}
```

本计算中未对后续步骤或封闭性做出任何假设。

### 同一两步外壳的精确障碍

对于 $b\ge3$，式 (21) 的最后一位数字是

```math
T_b^2(\mathcal A_{k,W})\equiv2\pmod b. \qquad\text{(22)}
```

该数因此不可能是形如 $10(b-1)^{k'}W'0^{k'+1}$ 且 $k'\ge0$ 的任一数位串：每一个这样的数位串均以零结尾。这一观察已排除了在所述域内每个单独起点经过恰好两步返回该外壳的可能性。

如果一个提出的恒等式保持相同的 $k$，并对所有 $k\ge2$ 使用固定的新的核心宽度 $\ell'$，则系数比较会给出另一个必要条件。将方程 (17) 应用于新的核心时，其首项系数为 $b^{\ell'+1}C$，因此 (21) 将要求

```math
b^{\ell'}=2B=2b^\ell. \qquad\text{(23)}
```

一个整数进制的整数次幂等于二仅在 $b=2$ 的情况下成立，此时 $\ell'=\ell+1$。在相同的二进制情形下，式（21）中的常数项消失。因此，这两个必要的代数条件均筛选出二进制。

这并 **不** 能证明所有二进制核心均满足闭合性。形式上解出新的二进制核心值，得到

```math
w'=c+v-2B,
```

但 $w'$ 仍必须符合其提议的宽度 $\ell+1$，且任何额外的核心限制也必须被验证。例如， $b=2,\ell=2,W=11$ 产生 $B=4,c=7,v=11$，从而得到 $w'=10$，这无法容纳在三个二进制数位中。在 $k=2$ 处，实际的两组加法给出

```math
101111000_2\ \xrightarrow{\;T_2^2\;}\ 1100010000_2,
```

其首位数字已与所需 `10` 外壳的数字不同。

$b\ge3$ 的障碍适用于这一精确的两步返回。它并不排除更长的递归、不同的外壳、不同核心的序列，或其他非回文不变集。

### 任意核心公式的穷尽有限交叉验证

以下命令枚举了每一个宽度为 $`\ell`$ 的以 $b-1$ 结尾的核，针对 $2\le b\le12$、 $1\le\ell\le4$ 和 $`k\in\{2,3,5\}`$，包括带有前导零的核。所有 **20,460** 参数情况均已通过验证。该命令检查了标准首个数位串、两个整数恒等式、 $c$ 的边界限制以及末位阻障。

```bash
python3 - <<'PY'
from lychrelf.core import int_from_digits, reverse_add

def digits_fixed(n, b, width):
    digits = []
    for _ in range(width):
        n, digit = divmod(n,b)
        digits.append(digit)
    assert n == 0
    return digits[::-1]

def rev_width(n, b, width):
    result = 0
    for digit in digits_fixed(n,b,width)[::-1]:
        result = result*b+digit
    return result

count = 0
for b in range(2,13):
    for ell in range(1,5):
        B = b**ell
        for w in range(b-1,B,b):
            r = rev_width(w,b,ell)
            c = w-B+b*(r+1)
            assert (b-2)*B+2*b-1 <= c <= b*B-1
            V = b*c-1
            v = rev_width(V,b,ell+2)
            for k in (2,3,5):
                q = b**k
                A = [1,0]+[b-1]*k+digits_fixed(w,b,ell)+[0]*(k+1)
                a = int_from_digits(A[::-1],b)
                assert a == b*B*(b+1)*q*q+b*(w-B)*q
                first = reverse_add(A[::-1],b).result
                H = ([1,1]+[0]*(k-1)+digits_fixed(V,b,ell+2)
                     +[b-1]*(k-2)+[0,1])
                assert first == tuple(H[::-1])
                assert int_from_digits(first,b) == b*B*(b+1)*q*q+b*c*q-(b*b-1)
                second = reverse_add(first,b).result
                assert int_from_digits(second,b) == (
                    2*b*B*(b+1)*q*q+b*(c+v-b*b*B)*q-(b-2)*(b+1))
                assert second[0] == (2 if b >= 3 else 0)
                count += 1
print('Checked arbitrary-core parameter cases:', count)
PY
```
