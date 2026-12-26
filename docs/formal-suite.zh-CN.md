# 普通反转相加的形式化核验

[English](formal-suite.md) · **简体中文** · [专题索引](topics.zh-CN.md)

## 算术接口

[算术模块](../formal/Ordinary.lean) 从除法和余数开始。对于 $`b>1`$，重复以下操作，直到商为零，从 $n$ 和 $r=0$ 开始。
```math
(n,r)\longmapsto(\lfloor n/b\rfloor,br+(n\bmod b)).
```
最终的 $r$ 是 `Ordinary.rev b n`。除法的次数是 `Ordinary.width b n`。轨道从 $x_0=n$ 开始，并满足 $`x_{t+1}=x_t+\mathrm{rev}_b(x_t)`$。

原始的 [词串证明](../formal/CodedLychrel.lean) 反而计算一个数位列表，从最低有效位开始。一个引理将任意初始累加器贯穿剩余的除法过程。两次反转结果一致。算术检验 $n=\mathrm{rev}_b(n)$ 等价于列表与其反转的相等性，即使 $n$ 以零结尾。在最后一步，两个列表具有相同的宽度，因此前导零不会引起歧义。严格的谓词包含时间零。 [正时间谓词](positive-steps.zh-CN.md) 从时间一开始。 `VanLandingham.strict_iff` 和 `next_iff` 连接定义，而 `of_strict` 特别适用于每一个具体的目录定理。

例如， `Ordinary.ternary` 表明，在每一个时间步，来自 381698223879930462812214215217 的三进制轨道与其自身的反转不同。定理 `Ordinary.six_a` 和 `Ordinary.six_b` 对两个明确的六进制起点也做出同样的陈述。这些命题使用自然数时间的普通算术。同一模块将 [数位增长估计](dyadic-growth.zh-CN.md) 转换为这种接口。

## 同长度下的认证计数

一个正整数列表满足 `OrbitCounts.Describes b d` 若每个条目具有宽度 $d$ 且永远避免回文数，且在任意两个不同位置上的条目从未在任何两个时刻相遇。这表明初始值各不相同，可通过取两个时刻均为零来得出。

[计数证明](../formal/OrbitCounts.lean) 给出了每个 $n\ge0$ 对应的列表大小。令 $`U_0=V_0=1`$ 的所有负索引为零，并且对于 $`k>0`$ 让
```math
U_k=U_{k-1}+2U_{k-22},\qquad V_k=V_{k-1}+V_{k-3}+V_{k-4}.
```

| 进制 | 精确宽度 | 构造列表的大小 | 已证明的下界 |
| ---: | ---: | ---: | ---: |
| 3 | $86+2n$ | $U_n$ | $1.136405^n/15$ |
| 6 | $112+2n$ | $`V_{n+1}+V_n`$ | $1.618033^n$ |

这些是具有所述宽度入口的轨迹数量的下界。它们并不衡量该宽度下利克瑞尔数的总数。一个轨道可能在其他宽度上也有贡献。特别是，该列表并未试图仅在轨道首次出现时对其计数。

| $n$ | 三进制列表 | 六进制列表 |
| ---: | ---: | ---: |
| 0 | 1 | 2 |
| 3 | 1 | 6 |
| 22 | 3 | 54,288 |
| 44 | 51 | 2,149,991,425 |
| 64 | 1,011 | 32,522,920,134,770 |
| 100 | 98,051 | 1,085,786,860,162,753,449,802 |

**证明。** 代码字母进行三进制下的 $1,22,22$ 对数位相加和六进制下的 $1,3,4$ 对数位相加。按首字母分割显式代码列表可证明递推关系且不产生重复项。在词证明中对齐轨道的比较迫使填充后的代码相等。对于两个总权重相同的代码，填充后相等意味着填充长度相等，因为每次添加零的权重为一。去除这一公共前缀后得到原始代码相等。该论证允许任意初始零字母数量。六进制外壳具有不同的初始宽度，分别为 110 和 112，且彼此永不相遇。因此，在宽度 $112+2n$ 时，我们可以将第一外壳中权重为 $n+1$ 的代码列表添加到第二外壳中权重为 $n$ 的代码列表中。

对于大小列中的任一序列 $F_n$，写出 $a,c$ 表示两个较大字母权重减一以及 $m=\max(a,c)$；然后写出 $`F_{n+1}=F_n+F_{n-a}+F_{n-c}`$ 表示 $n\ge m$。对于具有有理数 $r=x/y$ 且满足 $`x,y>0`$ 的情况，检查
```math
x^{m+1}\le yx^m+y^{a+1}x^{m-a}+y^{c+1}x^{m-c}.
```
由此由归纳法可得，若该性质在 $m$ 成立，则对 $x^n\le K y^n F_n$ 也成立。形式化证明通过检查 $y=10^6$ 中的不等式来验证，使用 $x=1136405,K=15$ 或 $x=1618033,K=1$。小数是精确的。其中不涉及任何实根求解器、浮点近似或在 $n=100$ 处对列表的枚举。

## 范围与复算

| 模块 | 命名定理 | 主要内容 |
| --- | ---: | --- |
| CodedLychrel | 17 | 显式起点，所有数位串，分离，返回恒等式 |
| [端点增长](../formal/EndpointGrowth.lean) | 5 | 外对数和与第一个无限带 |
| [二进制增长](../formal/DyadicGrowth.lean) | 6 | 更宽的范围和半步改进 |
| 普通 | 10 | 算术解释与个别起点 |
| 轨道计数 | 6 | 递推关系、列表大小与指数下界 |
| [运行证书](../formal/RunCertificate.lean) | 6 | 符号转换，反转与有限前缀 |
| [PowerBases](../formal/PowerBases.lean) | 9 | 所有二的幂进制，五位数起点和精确增长 |
| [PowerAncestors](../formal/PowerAncestors.lean) | 5 | 完整逆轨道，避让，深度界限和最小值 |
| [PowerCount](../formal/PowerCount.lean) | 8 | 不同的输入，完备性，以及每个偶进制的计数 |
| [EvenEntrance](../formal/EvenEntrance.lean) | 7 | 回文前驱、二的幂准则和十进制首次击中 |
| [入口张量](../formal/EntranceTensor.lean) | 8 | 指示器，配对因式分解，恒等子式，块规则和行独立性 |
| [梅森数](../formal/Mersenne.lean) | 9 | 短输入，梅森准则，低于 $b^4$ 的最小计数和精确计数 |
| [六位数](../formal/SixDigits.lean) | 12 | 精确的六位数字成员关系、深度、秩见证及因式分解 |
| [正向步数](../formal/PositiveSteps.lean) | 8 | 范兰迪金姆约定，转移，全前驱测试和十进制时间 |
| [重复数位](../formal/Repdigits.lean) | 9 | 每种长度的最大重复数字在二的幂进制中的表现 |
| [第一最小值](../formal/FirstMinimum.lean) | 5 | 最小的二进制和正时间四进制例子，严格界限 |
| [六步](../formal/SixSteps.lean) | 6 | 六位输入路径的两步测试 |
| [ShortSteps](../formal/ShortSteps.lean) | 7 | 短输入上的首次正向命中 |
| [FiveDelay](../formal/FiveDelay.lean) | 6 | 一个五位数家族，包含两个预设命中和无界延迟 |
| [入口边界](../formal/EntranceBound.lean) | 6 | 对数视界通过目标 |
| [FiveChains](../formal/FiveChains.lean) | 5 | 进位不变性及五位数前驱在和的层次上的唯一性 |
| [FiveCode](../formal/FiveCode.lean) | 6 | 单射坐标，加倍与取反 |
| [FiveDepth](../formal/FiveDepth.lean) | 4 | 从主导和的精确深度及可除性 |
| [FiveRoots](../formal/FiveRoots.lean) | 9 | 增长类、独特的缩放性和完整的所有进制前驱描述 |

见 [二的幂情况](power-entrance.zh-CN.md) 及其 [偶进制扩展](even-entrance.zh-CN.md)。陈述 `FiveRoots.complete` 描述了在任意整数进制下整个逆轨道中的成员关系。它结合了 [短输入](mersenne-ancestors.zh-CN.md)、 [五位数链](five-chains.zh-CN.md)、 [六位数行](six-ancestors.zh-CN.md) 以及目标本身。 [检查有限的输入路径](entrance-times.zh-CN.md) 提出了一个关于目标的独立无限问题。 [五位数](entrance-tensor.zh-CN.md) 和 [六位数](six-cuts.zh-CN.md) 的张量结果包含了超出形式秩见证的额外线性代数。计算目录在十二个进一步导出中使用了通用的 `RunCertificate` 检查器。

使用已安装的 Lean 4.35.0 工具链，包含 elan、leanchecker、leanexport 和 Nanoda 0.4.19。无需 Mathlib。

~~~sh
python3 -B scripts/verify_formal_suite.py --keep build/formal-export
python3 -B scripts/verify_formal_suite.py --saved build/formal-export
~~~

第一条命令编译并复算 24 个模块，然后导出所有 179 个定理在一个依赖闭包中。第二条命令使用已保存的术语。两者均检查导出内容包含每个选定的定理，并且仅包含允许的公理 `propext`、 `Classical.choice` 和 `Quot.sound`。Lean 和 Nanoda 均检查 6,915 的声明及其共享依赖关系。在 24 个临时副本中， [驱动器](../scripts/verify_formal_suite.py) 用一个类型替换每个副本中的一个证明项，覆盖所有 24 个模块。两个内核都必须拒绝每个损坏的导出。Nanoda 在移除 `Quot.sound` 权限时也拒绝原始术语。 [报告](../results/formal_suite.json) 记录文件、哈希值、工具版本以及被测试的陈述。

这些验证确认了所列陈述。它们不涵盖有限搜索、三进制最前驱计算、轨迹边界最优性、优先级、在有限增长边界之后的覆盖密度计算、 [闭式解和渐近行为](ancestor-counts.zh-CN.md)、实数近似估计，或关于十进制 196 的任何结论。
