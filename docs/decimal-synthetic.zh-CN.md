# 十进制进位系统的合成算术上同调

[English](decimal-synthetic.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**结论。** 两个真实 202 位整数的记录差异，在 SAC II 的正合实现后，生成 53 行进位模的整个本原部分。以自然对数为单位，其长度为 $\log A$。有限的 ATG 计算取极限也得到这个值。本原模甚至能区分非周期的中性记录。这衡量的是拼接障碍，尚未给出永远避开回文的十进制轨道。

我们采用 OpenAI [预印本集](https://github.com/openai/math/blob/main/history.md)中的两项工作。《合成算术上同调 II》提供[洛朗模的正合实现](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5283-L5314)与[马勒测度长度定理](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105)。《算术张量几何》提供[阿贝尔码的高斯切分公式](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048)。它们回答不同的问题。

## 1. 进位方程给出的洛朗模

沿用[整数投影](decimal-projection.zh-CN.md)中的 $A=2^{11}11^{21}$、 $B=5^{21}$、 $C=2^{21}$ 和相位。一次平移跨过 53 次相加。在 $R=\mathbb Z[z,z^{-1}]$ 上定义方阵 $L$，各行为

```math
(Lq)_i=(d_i+1)q_i-d_iq_{i+1},\qquad q_{53}=zq_0 .
```

记 $P=A-Bz$ 和 $M=R^{53}/LR^{53}$。行列式只有两个置换项，得到 $\det L=CP$。伴随矩阵表明 $CP$ 零化 $M$。由于 $P$ 模 2 可逆，且模 $C$ 时由 2 生成的理想幂零，逆元可以提升，所以理想 $(C)$ 和 $(P)$ 互素。于是有直和 $M=M_2\oplus M_P$，两部分分别被 $C$ 和 $P$ 零化。

令 $z=A/B$，则 $R/(P)$ 同构于 $\mathbb Z[1/(AB)]$。互素性保证商环内 $A,B$ 都可逆，由本原性和高斯引理可知核正是 $(P)$。所有 $d_i$ 及 $d_i+1$ 在其中都可逆。消去 52 个变量可得 $M_P\simeq R/(P)$。具体地，本原行 $G$ 满足

```math
G(Lq)=Pq_0,\qquad G(e_{52})=B.
```

因此它在 $M_P$ 上诱导同构，在 $M_2$ 上为零。这里的变量表示时间，没有假设反转相加轨道上的整数带有伽罗瓦作用。

## 2. 为什么一组真实差异已经足够

[两个起点](decimal-packed.zh-CN.md)的增位标记相同，中性读数只在时刻 51 和 104 不同。只保留记录的两段，把**差值**在其他位置补零。这样做没有假定任一整数在第 106 步以后的行为。对有限段右端序列使用洛朗表示 $\sum_r f_r z^{-r}$。忽略总符号，差值为 $v'=(z^{-1}-1)v$，其中 $v=11e_{51}$。

[两条系数恒等式](../formal/SignalPulse.lean)给出次数至多为一的整系数向量多项式 $u$，满足 $Lu=Pv$ 和 $u_0=22B$。此外 $G(v)=22B$ 在 $R/(P)$ 中可逆。因此 $v$ 生成 $M_P$，且零化理想恰为 $(P)$。在这个整环上乘以 $z^{-1}-1$ 是单射。所以 $Rv'\simeq R/(P)$，并且

```math
M_P/Rv'\simeq R/(P,z-1)\simeq\mathbb Z/(A-B)\mathbb Z .
```

在这一步，观测到的元素还不能生成整个本原模。上式非零的商正是实现函子将消去的差别。

## 3. 直接应用 SAC II

选取论文中单个指定轴上的秩一参考格 $W$。使用论文按二进拆分、取秩极限构造的可逆平移 $U$，令 $z$ 作用为 $U$。这里不能随意用有限置换或十进制数字串上的平移替代这个算子。上面的模都是指定洛朗环上的有限生成模，且零化理想含非零多项式，因而都是挠模。这就核对了 SAC II 对 $E(M)=W\otimes_R M$ 的适用条件。

* 正合性保持 $Rv'$ 到 $M_P$ 的单射。由于 $P$ 与 $z-1$ 没有公共不可约因子，商的支撑位于余维二。[SAC II 消去该商](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5365-L5388)，于是 $E(Rv')\to E(M_P)$ 是同构。
* 在高度一处局部化这个方阵表示，用行列式赋值读出 $(2)$ 的重数为 21、 $(P)$ 的重数为 1，没有其他项。由于 $A>B>0$，在单位圆上平均 $\log|A-Bz|$ 得到 $\log A$。

```math
\ell(E(M_2))=21\log 2,\qquad
\ell(E(Rv'))=\ell(E(M_P))=\log A,\qquad
\ell(E(M))=\log(CA).
```

第一项是 2 准素长度。第二项属于唯一可除部分，在每个局部实现中都不可见。马勒测度定理使 $P(U)$ 在该格的每个有限约化上可逆。这里说的是合成对象。普通时间有限闭合却能检测到同一差异。混淆两种操作会把实例的结论颠倒。

更一般地，任取两条段数相同且为正、彼此不同的有限中性记录。根据[奇数模判据](decimal-projection.zh-CN.md)，其投影在 $R/(P)$ 中非零，因为模 $P$ 为零的元素在闭合后也必然为零。乘以 $C$ 消去可能的 2 准素分量。余下的元素在 $\mathbb Z[1/(AB)]$ 中生成一个商有限的理想，所以经过实现后仍生成整个本原部分。

## 4. 紧群中的非周期记录

将特征标在 $z$ 的各次幂上的值作为坐标， $R/(P)$ 的庞特里亚金对偶便有具体模型

```math
X_P=\{x\in(\mathbb R/\mathbb Z)^{\mathbb Z}\mid Ax_r-Bx_{r+1}=0
\ \text{ for all } r\}.
```

正如 [SAC II 的说明](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5390-L5407)，平移的熵为 $\log A$。下面给出一个显式不变子系统。对于双向无限的 53 位中性记录段序列 $s_r$，利用[整数标签](../formal/SignalLabel.lean)定义

```math
x_r=\sum_{j\ge0}\frac{B^j}{A^{j+1}}g(s_{r+j}) .
```

级数一致收敛，实数值落在 $[0,1/2)$，且 $Ax_r-Bx_{r+1}=g(s_r)$。所以模一约化后得到 $X_P$ 中的点。该区间内的代表元唯一，因此只用相邻两个坐标就能恢复整段 53 位记录。这是从紧空间出发、与平移交换的连续单射，故与其像共轭。像的熵为 $53\log 2$，只施加[增位翻转规则](decimal-hidden.zh-CN.md)后为 $32\log 2$。这里嵌入的是抽象记录。真实十进制轨道还有其他约束。

减去恒定数位和九以后，归一化标签将中性右端的投影除以 55。双向本原群中可以这样做，因为 55 在模 $P$ 下可逆。单向序列则直接使用归一化标签本身。[Lean 证明](../formal/DecimalSequence.lean)，两条这样的标签序列之差能写成有界**整数**序列 $x$ 的 $(Ax_r-Bx_{r+1})_r$，当且仅当两条记录相同。若有一项为正，此后每步至少增加一，取负即可处理负值。不需要假定存在向过去的延拓。

## 5. 有限 ATG 检查及其极限

在表示中分别加入 $z^n=1$ 或 $z^n=-1$，得到阶为 $N_n=A^n-B^n$ 或 $K_n=A^n+B^n$ 的本原循环群。可以代入 $A/B$，因为分子分母在这些阶下都可逆。这两个阶是互素的奇数。因此，闭合 $2n$ 段时，在原有阶为 $N_n$ 的分量上增加了阶为 $K_n$ 的循环分量。取 $n=1$ 时，真实实例的差异在旧分量中为零，在新分量中为生成元。

为了比较相距一个单位的两处商群标签，取相应有限阿贝尔群两份拷贝的对角子群。其张量在任意域上都是相同标签的基向量对之和。每个分离这两处的切分都有等于群阶的秩。在整个欧氏平坦空间上取普通谱系统，ATG 公式给出 $\log_2 N_n$ 和 $\log_2 K_n$。它们是完整商群相等张量的值，不是可实现十进制记录的数量。转为自然对数并除以按段计的半周期，得到

```math
\frac{\log N_n}{n}<\ell(E(M_P))=\log A<\frac{\log K_n}{n},
\qquad
\frac{\log K_n-\log N_n}{n}
=\frac1n\log\frac{1+(B/A)^n}{1-(B/A)^n}\longrightarrow0 .
```

对于**局部**中性字母表，精确相容张量是 $2^{53n}$ 个标签上的对角张量，在该几何配置下取值 $53n$。[三点计算](decimal-hidden.zh-CN.md)还衡量了模八可见的部分。这些熵值本身都不能保证某个指定的有限整数支持无限长的合法列序列。

## 6. 核验范围

[双内核报告](../results/decimal_signal_lean.json)核验了十进制实例、 $Pv$ 的两条系数恒等式、标签界、无限编码的整数版本以及数位判据。洛朗模计算、紧群解释和两篇预印本的应用属于本文的数学论证。即使预印本后续修订，十进制判据也有独立证明。
