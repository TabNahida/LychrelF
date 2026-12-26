# 偶数有符号根消失的居中同余判据

[English](odd-pulse-centered-root-criterion.md) · **简体中文** · [专题索引](topics.zh-CN.md)

## 结果与适用范围

偶数两列屏障可以保留比 [无限族定理](odd-pulse-family-extinction.zh-CN.md) 中使用的绝对内存界限更多的信息。对于在偶数相对相位 t 处的强制有符号根访问，通过根符号ε对精确内存及其形式中心进行定向：

    sbar=epsilon*s, sbar0=epsilon*s_t^0, epsilon in {-1,1}.

每一个实际的两列幸存者都必须满足

    sbar=3 modulo four,
    sbar modulo 4m in T={m-4,m,3m-6,3m-2}.             (1)

特别是生存要求 |s|≥ m-4，略强于之前的 m-6 阈值。更精确地，设

    kappa=floor((t-2)/3),
    A={((v-sbar0)/4) modulo m : v in T},
    D=min_{a in A} min(a,m-a), taking 0<=a<m.          (2)

如果 D>kappa，则在相位 t+1 时完整种子尾部为空。该测试允许任意早于的普通或例外边界接触。它仅是路径存在的充分条件，而非原始路径存在的精确检验。

在十九个存档的算术控制中，十四次偶数访问通过（2）。其中三次未能通过早期的非中心化、特定访问幅度标准。这是对已证明标准的一个有界应用；本文不声称在每种合格进制中，每一次偶数访问都满足该标准。五次奇数访问超出了该标准的假设范围。现有的无限族证明及其证书保持不变。

## 1. 假设与有向剩余类

使用平稳正、双临界、赋值为二的脉冲缩减，结合模四下的 b=2m+1、 m>=27 和 m=3。相对相位零是第一个临界 A 点，当需要时需对参考进行取反。起点处于相位二，相对终点为 J=P-2，P 为临界半周期。 [临界根协圈](odd-pulse-critical-root-cocycle.zh-CN.md) 在 7<=t<=P-4 处给出一个唯一的带符号根访问。本笔记假设 t 为偶数。因此其前一列和根列均位于有效非临界尾部，且为 t+1<=J-1。

将带符号的根坐标表示为 epsilon*5/2 模 N=4m+9。在正根处，其参考归一化值为 r=1；在负根处，其值为 r=2m-1。在负根处的补码操作将 ρ 映射为 2m - ρ，r 映射为 1，且 ( s,h) 映射为 (-s, -h)。因此，正方向始终具有精确的提升。

    2rhobar=2+sbar+hbar*m, hbar odd.                  (3)

对于 t=2n+2，精确的正式根公式是

    s_t^0=4n-8*ell(B)-epsilon,
    B=floor(3*4^n/N),

其中 ell 计算的是奇数的四进制数位。因此 sbar0=-1 模四。每一个实际的内存都是 s_t=s_t^0+4Z_t，所以即使在例外历史之后， sbar=3 仍模四为偶数。这里，符号修正定理给出

    sbar=sbar0+4*eta, eta=epsilon*Z_t,
    |eta|<=kappa.                                    (4)

形式中心由参考轨道确定。它不是一个被人为选择的自由参数，目的是使充分准则成立。

## 2. 根据其精确的四进制余数类筛选根存活者

[两列定理](odd-pulse-root-window.zh-CN.md) 给出了必要的正向根层集合

    rhobar in V={m-2,m-1,m,m+1,2m+1}.                (5)

它包含前一列。从根本身开始任意纤维并不能证明（5）。早期的边界接触不会使其无效，因为其证明使用了必要的原始归一化法则，包括 -1 和 b 的交换。

对于（5）中的每个值，代入 sbar=2rhobar-2-hbar*m。奇数高度有两种可能的模四类。由于 m=3 模四，恰好有一类使得 sbar=3 模四：

| rhobar | 所需 hbar 对四的模 | sbar 模 ulo 4m | 绝对值最小的代表元 |
| --- | ---: | --- | --- |
| m-2 | 3 | 3m-6 | m+6 |
| m-1 | 1 | m-4 | m-4 |
| m | 3 | 3m-2 | m+2 |
| m+1 | 1 | m | m |
| 2m+1 | 3 | m | m |

这证明了（1）。这些代表是正数且小于 4m，对于 m>=27 而言。它们在长度为 4m 的剩余圆上的到零的距离给出了最后一列。最小距离是 m-4。特别地，原先的最小 m-6 可能性具有错误的模四类，无法出现在起点历史中。

该表在必要集合（5）上所作的算术运算中是精确的。它并不断言表中列出的每一个值、高度或内存均可通过合法的原始路径达到，或 m-4 可由实际的临界种子幸存者获得。在解释充分准则的失效时，这些区别至关重要。

## 3. 中心区间测试

合并 (1) 和 (4)。对于某些属于 T 的 v，任何存活的历史必须满足

    sbar0+4*eta=v modulo 4m.

v 和 sbar0 都是模四等于三。因此，它们的差 v - sbar0 作为整数是可被四整除的，且该同余关系等价于

    eta=(v-sbar0)/4 modulo m.                        (6)

这是整数同余的精确除法。它不将四视为模 4m 的单位。在 (6) 中每个类，由 [ 0,m -1] 中的 a 表示，当且仅当 min(a,m-a)<=kappa 时，其成员位于闭区间 [- kappa,kappa] 内。因此，每个类恰好遗漏该区间当且仅当 D>kappa。在此情况下，不存在实际路径能同时经过两列，且在 t+1<=J-1 处前沿为空。

更简单的充分不等式是

    |s_t^0|+4*kappa < m-4,                           (7)
    2t-3+4*kappa < m-4.                             (8)

方程（7）保留了精确中心但舍弃了剩余类的位置；方程（8）进一步用该中心的最坏情况上界替代了该中心。两者均蕴含（2）。完整的模条件可以排除位于其他可接受剩余类之间的区间，即使该区间并不包含在对称区间（-( m-4),m-4) 内。本文并未声称已找到一个实际的起点轨道来实现这一额外优势。

如果 D<=kappa，则该判据无结论。可接受的修正仍可能无法通过合法的例外列实现，或其相关的根值可能不满足原始进位条件。同样，根窗口注记中的奇根局部见证者无法由（1）进行检验：它们的局部输出字母表不同。局部见证者也不必满足以种子为中心的带状结构（4）。

## 4. 有界算术控制

输入是之前归档的文件 `results/odd_pulse_critical_root_cocycle.json`、 SHA-256、 `1dc13cd24766aab3ceed2feeddfcf908b180f3c4fe7566f60b9f6ccfe6e80362`。其十九个形式根记忆被独立地从精确整数商数位计数中重建，然后用于评估新的标准。未复算任何原始尾部或根到起点的历史记录。

十四次偶数访问给出：

| b 进制 | 根相位 t | 有向中心 sbar0 | kappa | 最近可容许修正距离 D | 边距 D-κ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 887 | 90 | -9 | 29 | 109 | 80 |
| 1455 | 176 | 3 | 58 | 180 | 122 |
| 1983 | 158 | -17 | 52 | 244 | 192 |
| 2295 | 746 | 87 | 248 | 264 | 16 |
| 2447 | 354 | 15 | 117 | 301 | 184 |
| 2703 | 556 | 35 | 184 | 328 | 144 |
| 2823 | 292 | 3 | 96 | 351 | 255 |
| 3495 | 174 | -49 | 57 | 425 | 368 |
| 4247 | 354 | 23 | 117 | 524 | 407 |
| 4727 | 268 | 35 | 88 | 581 | 493 |
| 5463 | 984 | 67 | 327 | 665 | 338 |
| 5927 | 662 | 127 | 220 | 708 | 488 |
| 6015 | 294 | -17 | 97 | 748 | 651 |
| 7743 | 1030 | -89 | 342 | 946 | 604 |

之前的针对访问的界限 2t-3+4*kappa<m-6 通过了其中十一项。中心化准则增加了进制 2295、 2703 和 5463。仅将 m-6 替换为 m-4 在最坏情况界限中仍仅通过十一项。所有十四项也都满足更简单的中心化界限（7），因此该有限表格展示了保留精确形式中心的好处，而非全余数测试所带来额外的观察优势。后者是独立证明的优化方法，未来可用于算术控制。

五个不适用的奇数访问出现在进制 3327、 4191、 4911、 5847 和 10047 中。它们并非该充分定理的反例。十四项独立结论源于该准则及其精确的算术数据；不声称十九进制选择的完备性或无界外推。

## 5. 可复现的只读有限计算

从仓库根目录运行以下命令。它读取归档的算术数据，重新计算每一个形式化内存，并打印上述表格。它不会创建新文件，也不会导入任何原始列求解器。

```sh
python3 -B - <<'PY'
import json
from pathlib import Path

data = json.loads(Path('results/odd_pulse_critical_root_cocycle.json').read_text())
old_passes, centered_passes, magnitude_passes, added, odd = 0, 0, 0, [], []
for item in data['controls']:
    root = item['signed_root_visit']
    b, t, eps = item['base'], root['phase'], root['sign']
    m, N, n = (b-1)//2, 2*b+7, root['n']
    assert t == 2*n+2+(t % 2)
    numerator = 6*4**n+5*eps if t % 2 == 0 else 12*4**n-5*eps
    assert numerator % N == 0
    assert numerator//N == int(root['quotient_decimal'])
    B = 3*4**n//N
    assert B == int(root['quotient_digits_decimal'])
    remaining, ell = B, 0
    while remaining:
        ell += (remaining % 4) % 2
        remaining //= 4
    s0 = 4*n-8*ell-eps if t % 2 == 0 else -4*n+8*ell+3*eps
    assert s0 == root['memory'] == root['predicted_memory']
    if t % 2:
        odd.append(b)
        continue
    center, kappa = eps*s0, (t-2)//3
    assert center % 4 == 3
    T = (m-4, m, 3*m-6, 3*m-2)
    assert all((v-center) % 4 == 0 for v in T)
    residues = [((v-center)//4) % m for v in T]
    D = min(min(a, m-a) for a in residues)
    old = 2*t-3+4*kappa < m-6
    centered, magnitude = D > kappa, abs(s0)+4*kappa < m-4
    assert not magnitude or centered
    old_passes += old
    centered_passes += centered
    magnitude_passes += magnitude
    if centered and not old:
        added.append(b)
    print(b, t, center, kappa, D, D-kappa)
assert (old_passes, centered_passes, magnitude_passes) == (11, 14, 14)
assert added == [2295, 2703, 5463]
assert odd == [3327, 4191, 4911, 5847, 10047]
print('Counts:', old_passes, centered_passes, magnitude_passes)
print('Additional certified even visits:', added)
print('Odd visits outside the criterion:', odd)
PY
```

分别对 m=27,31,443,1147 进行直接代入检验，核查了余数表、其 m-4 最小值以及 interval/congruence 的等价关系。这些有限检验补充了第 1-3 节；该证明不依赖于其参数截断。无需修改任何先决文件或证书。
