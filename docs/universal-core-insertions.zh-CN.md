# 完整核心文法提示的两种通用插入

[English](universal-core-insertions.md) · **简体中文** · [专题索引](topics.zh-CN.md)

在任意整数进制 $b\ge2$ 中，作为固定源连续段家族缺失成员首次获得的两个词，对 **每一个** 返回核心链是有效的。其有效性不依赖于该进制中出现的完整七节点语法。

本文通过展示所有中间数位串，并将每个新的算术缺陷表示为原始四个缺陷的线性组合，证明了两种构造方法。这两种构造均将核心的宽度从 $\ell$ 变为 $5\ell+7$。它们保持了已存在的接受进制；它们并未发现新的接受进制。未提出任何新颖性、逆向性、全域唯一编码，或普通轨道分离。

## 1. 源假设与两个输出

采用最高有效位优先的固定宽度数位串。设 $M=b-1$，令一横杠表示对 $M$ 的数位逐位补码，且在反转与拼接过程中保留所有前导零。假设 $W,Z,F,Y$ 是宽度为 $\ell,\ell+1,\ell+1,\ell+2$ 的有效数位串，满足条件 $\ell\ge1$，并满足精确的返回核心链。将其数值表示为 $w,z,f,y$，其固定宽度的反转表示为 $`w^*,z^*,f^*,y^*`$。在 $B=b^\ell$ 的条件下，上述假设成立。

```math
\begin{aligned}
z&=w+bw^*+M-B,\\
f&=z+z^*+1,\\
y&=f+bf^*+M-bB,\\
y+y^*+1&=MbB+bw.
\end{aligned} \qquad\text{(1)}
```

在完成这四个算术运算后，返回的核心为 $G=MW0$。同时设置 $H=0ZM$，其宽度为 $\ell+3$。这是从 $G$ 通过精确填充恒等式得到的第一个中间数位串；它也是根据其定义直接有效的字面量数位串。定义

```math
\begin{aligned}
I(W)&=W0\overline F M\,F0\overline F M\,W,\\
II(W)&=W00\overline W M\,F0\overline W MM\,W.
\end{aligned} \qquad\text{(2)}
```

该符号表示包含唯一确定的源链，而不仅仅是任意选择的数位串 $F$。每个输出的位数为 $N=5\ell+7$。

对于源码 26 进制 和 $W=\texttt{6E7}$、 $F=\texttt{DGFD}$，使用字母表 `0123456789ABCDEFGHIJKLMNOP`，两个 22 位 输出是

```text
I(W)  = 6E70C9ACPDGFD0C9ACP6E7
II(W) = 6E700JBIPDGFD0JBIPP6E7
```

要么可以替代 $W$ 在 [现有 26 进制 外壳](base26-core-analysis.zh-CN.md) $`\texttt{1N5ELA6C}\,P^k W0^k\,\texttt{D59ME5N}`$ 中，对于每一个 $k\ge1$。源外壳证明提供了不变的非回文端点。

**定理。** (2) 中的两个数位串均满足精确两核映射的返回，且满足每一个中间位数条件。其完整的四阶段链如下：

| 阶段 | 插入 I | 插入 II |
| ---: | --- | --- |
| 0 | $W0\overline F M F0\overline F M W$ | $W00\overline W M F0\overline W MM W$ |
| 1 | $Z\overline Y Y\overline Y Z$ | $ZM\overline Z Y\overline Z0Z$ |
| 2 | $F0\overline W M G0\overline W M F$ | $F0\overline F G\overline F MF$ |
| 3 | $Y\overline Z H\overline ZY$ | $Y\overline Y Z\overline YY$ |

对于两列而言，其位数均为 $N,N+1,N+1,N+2$。相位 3 之后的操作产生恰好为 $M V_0 0$ 的结果，其中 $V_0$ 是 阶段 0 数位串。此处及以下，一个数位串可以以零开头而不会失去其指定的位数。

## 2. 精确拼接与源缺陷

对于一个词 $C$，存储三元组

```math
(v_C,r_C,p_C)=(\mathrm{val}(C),
                 \mathrm{val}(C^{\mathrm{rev}}),b^{|C|}).
```

连接与补集满足

```math
\begin{aligned}
(v_{AB},r_{AB},p_{AB})
  &=(v_Ap_B+v_B,\ r_Bp_A+r_A,\ p_Ap_B),\\
(v_{\overline A},r_{\overline A},p_{\overline A})
  &=(p_A-1-v_A,\ p_A-1-r_A,\ p_A).
\end{aligned} \qquad\text{(3)}
```

这些恒等式适用于零数位、最大数位以及带前导零的数位串。它们能够无需猜测长输出数位串的进位情况，提供相位表中的每一项内容。

对于代数部分，暂时将 $`b,B,w,w^*,z,z^*,f,f^*,y,y^*`$ 视为独立变量。定义四个源缺陷，其符号固定如下：

```math
\begin{aligned}
E_1&=z-w-bw^*-M+B,\\
E_2&=f-z-z^*-1,\\
E_3&=y-f-bf^*-M+bB,\\
E_4&=y+y^*+1-MbB-bw.
\end{aligned} \qquad\text{(4)}
```

它们在恰好四个源方程（1）上消失。设 $`v_i,r_i`$ 为新相位词的值及其反转。

```math
\begin{aligned}
\Delta_0&=v_0+br_0+M-b^N-v_1,\\
\Delta_1&=v_1+r_1+1-v_2,\\
\Delta_2&=v_2+br_2+M-b^{N+1}-v_3,\\
\Delta_3&=v_3+r_3+1-Mb^{N+1}-bv_0.
\end{aligned} \qquad\text{(5)}
```

(5) 式中的幂为 $b^N=b^7B^5$ 和 $b^{N+1}=b^8B^5$。这些是四个实际的新核心方程余数，具有原始指定的位数。未使用超出其位数范围的值的反转。

## 3. 插入 I：完整值表与约简

定义

```math
\begin{aligned}
\kappa&=b^7B^4,&\rho&=\kappa+1,\\
\eta&=b^5B^3-b^3B^2+bB,&
C&=b^6B^4-b^4B^3+b^2B^2-B.
\end{aligned}
```

注意 $bC=\kappa-\eta$。将 (3) 应用于插入-I 数位串得到

| 阶段 | $v_i$ | $r_i$ |
| ---: | --- | --- |
| 0 | $\rho w-\eta f+C$ | $`\rho w^*-\eta f^*+bC`$ |
| 1 | $\rho z-\eta y+bC$ | $`\rho z^*-\eta y^*+bC`$ |
| 2 | $\rho f-b\eta w+C-MB$ | $`\rho f^*-b\eta w^*+\kappa-b\eta`$ |
| 3 | $\rho y-b\eta z+\kappa-b\eta$ | $`\rho y^*-b\eta z^*+bC-bMB`$ |

例如，第一个值直接展开为

```math
\begin{aligned}
v_0={}&b^7B^4w+b^5B^3(bB-1-f)+Mb^4B^3\\
     &+b^3B^2f+bB(bB-1-f)+MB+w\\
   ={}&\rho w-\eta f+C.
\end{aligned}
```

反转值通过反转九个段落、使用其完整宽度，并收集 $`w^*,f^*`$ 项获得。其余行遵循(3)中相同的两条规则，包括字面定义 $G=MW0$ 和 $H=0ZM$。

将（5）代入可得精确的多项式恒等式

```math
\boxed{\begin{aligned}
\Delta_0&=-\rho E_1+\eta E_3,\\
\Delta_1&=-\rho E_2-\eta E_4,\\
\Delta_2&=b\eta E_1-\rho E_3,\\
\Delta_3&=b\eta E_2+\rho E_4.
\end{aligned}} \qquad\text{(6)}
```

对于一个显式的首行检查，

```math
\begin{aligned}
\Delta_0={}&\rho(w+bw^*-z)-\eta(f+bf^*-y)\\
 &+C(1+b^2-b)+M-b^7B^5.
\end{aligned}
```

使用 $`w+bw^*-z=B-M-E_1`$ 和 $`f+bf^*-y=bB-M-E_3`$，变量项成为（6）式的首行。其余常数通过直接代入消失：

```math
\rho(B-M)-\eta(bB-M)+C(1+b^2-b)+M-b^7B^5=0.
```

其余三行是通过相同的系数集合得到的；(6) 在施加 $E_i=0$ 之前记录了全部内容。因此，当 (1) 成立时，所有四个新的余数均消失。

## 4. 插入 II：完整值表与约简

保留 $\kappa=b^7B^4$ 并放置

```math
\delta=\kappa-b^5B^3-b^2B+1,\qquad \iota=b^3B^2.
```

为简洁起见，定义五个常量，均为 $b,B$ 的多项式：

```math
\begin{aligned}
u_0&=b^5B^4-b^4B^3+b^2B^2-B,\\
u_1&=\kappa-b^5B^3+\iota-b^2B,\\
u_{1r}&=b^6B^4-b^5B^3+\iota-bB,\\
u_2&=b^6B^4-b^4B^3+\iota-bB,\\
u_3&=\kappa-b^5B^3+b\iota-b^2B.
\end{aligned}
```

直接拼接得到

| 阶段 | $v_i$ | $r_i$ |
| ---: | --- | --- |
| 0 | $\delta w+\iota f+u_0$ | $`\delta w^*+\iota f^*+u_1`$ |
| 1 | $\delta z+\iota y+u_1$ | $`\delta z^*+\iota y^*+u_{1r}`$ |
| 2 | $\delta f+b\iota w+u_2$ | $`\delta f^*+b\iota w^*+u_3`$ |
| 3 | $\delta y+b\iota z+u_3$ | $`\delta y^*+b\iota z^*+u_3`$ |

特别是，两个 阶段 1 常数不同： $ZM\overline ZY\overline Z0Z$ 中的零在反转操作下位置发生变化。值与反转值列不得相互等同。

与（4）～（5）相同的缺陷和剩余类，这些表达式给出

```math
\boxed{\begin{aligned}
\Delta_0&=-\delta E_1-\iota E_3,\\
\Delta_1&=-\delta E_2+\iota E_4,\\
\Delta_2&=-b\iota E_1-\delta E_3,\\
\Delta_3&=-b\iota E_2+\delta E_4.
\end{aligned}} \qquad\text{(7)}
```

方程（6）和（7）是在所有十个变量上的自由整数多项式环中的恒等式。它们在专门化 $B=b^\ell$ 或使用实际的数位串反转之前，建立了进制与源数位宽度的统一性。将源缺陷设为零可证明两条输出链。

## 5. 宽度域、迭代以及与先前提升的关系

每个显示的段都是一个有效的数位串：原始的四个数位串、它们的补码、零，或最大数位。所构造的相位长度恰好为 $N,N+1,N+1,N+2$。因此，即使其首位数位为零，它们的值仍落在规定的半开区间内。

第一个方程 $\Delta_0=0$ 表示第一个中心表达式就是显示的 阶段 1 数位串，因此它处于其位数域内。下一个方程给出了宽度为 $N+1$ 的显示 阶段 2 数位串。第三个方程对相位 3 以宽度 $N+2$ 进行同样的处理。最后， $\Delta_3=0$ 给出了一个有效的宽度为 $`(N+2)`$ 的数位串 $MV_00$。这一序列依次验证了使用核心映射所必需的每一个域条件。单独的一个最终等式无法确立这些中间条件。

因此，无论哪种插入操作均可再次应用于其自身输出，以完整的显示链作为新的源。在任意一组 $n$ 选择下，核心宽度满足

```math
\ell_{n+1}=5\ell_n+7,\qquad
4\ell_n+7=5^n(4\ell_0+7). \qquad\text{(8)}
```

这使得每个现有源都产生无界的宽度。它并未证明不同的选择历史会生成不同的数位串。一个兼容的外层外壳可将任何构造出的核心转换为通常的四相非回文外壳族，利用此前已证明的外层恒等式和端点不等式。外层外壳仍作为一个独立的假设存在。

在 $a=0\overline F$、 $\beta=0\overline W$ 的 [完整语法](shared-core-grammar.zh-CN.md) 表示法中， 阶段 0 数位串为 $WaMF aMW$ 和 $W0\beta MF\beta MMW$。在 26、 1010 和 1106 进制下，这些已被证明是固定源回文连续段提升子语言之外的原始代表。本定理将其 **成员关系** 扩展至每一个有效的源链。它并未将特殊完整语法、其原始分类或其子语言计数公式扩展至每一个进制。

## 6. 发现、精确检验与独立验证

初始的有界探测将候选公式应用于运行提升审计所归档的全部 71 条源链，覆盖 13 个进制。所有 142 个结果均成功返回。这一观察提示了该定理，但并未证明它。识别出四个中间数位串导致得到（6）—（7），这些公式取代了有限的观察结果，提供了一个统一的代数证明。

```sh
python3 scripts/certify_universal_core_insertions.py
python3 scripts/validate_universal_core_insertions.py
python3 scripts/review_universal_core_insertions.py
python3 -m unittest discover -s tests -p 'test_universal_core_insertions.py' -v
```

[生成器](../scripts/certify_universal_core_insertions.py) 拥有自己十变量稀疏多项式实现。它利用（3）式从字面段构造数值、反转和宽度幂，然后精确检查所有八个残余恒等式（6）—（7）。它不修改或复用早期六变量多项式实现的变量配置。每个源链和每个构造链也通过整数运算进行验证，共涉及 568 个构造相变。

[独立验证者](../scripts/validate_universal_core_insertions.py) 不导入构造函数及其多项式实现。它使用第 3 至 4 节中的显式表以及对十个变量的不同的稀疏单变量编码，进制为 16。每一个中间的多重次数均被追踪；最大的变量次数为 $(9,5,1,1,1,1,1,1,1,1)$，均低于 16，因此单项式不会发生碰撞。它独立验证了所有八个无限制的剩余恒等式。

在所有 142 条存档的链上，它还检查了 1136 的实际数位值及其反转公式，所有位数，以及全部 568 个相位转换，使用直接的列运算。移位的 first/third 操作明确处理顶层减法； second/fourth 操作明确从进位一位开始。因此，该检查采用了与生成器整体整数方程不同的算术路径。

一个独立的 [词位表回顾](../scripts/review_universal_core_insertions.py) 分别转录数位串并通过对位置求和进行扩展。它验证了所有 16 个无限制的 数值及其反转 恒等式以及所有八个宽度恒等式 against 显式表格，然后审查域论据。其 [审查存档](../results/universal_core_insertion_review.json) 报告无任何问题。五项重点测试检查了残差审计、字面意义上的 26 进制 数位串及其相位、对损坏中间状态的拒绝、混合插入迭代，以及与早期六变量多项式实现的隔离。

[构造档案](../results/universal_core_insertions.json) 和 [验证记录](../results/universal_core_insertion_validation.json) 保留了每一个相位数位串及其相关的源哈希值。未进行更宽进制的搜索。该定理基于恒等式和位数论证；有限检查将这些公式与其实现绑定。
