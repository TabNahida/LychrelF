# 带两个独立返回核心的通用包裹结构

[English](universal-core-wrappers.md) · **简体中文** · [专题索引](topics.zh-CN.md)

前两个插入构造是以下更一般的闭包定理的特例。在相同进制下，可以独立选择两条有效的核心链，其宽度可以无关，且缠绕段可具有任意非负延伸。这在每一个整数进制中产生一条新的有效返回链 $b\ge2$。

这是一个构造性闭合陈述。它既未在没有来源的情况下提供一个接受基，也未证明由内部核心表示的独立标准整数是利克瑞尔数。应用一个兼容的外壳仍是一个独立的步骤。未提出任何新颖性或轨道分离的主张。

## 1. 独立源与运算

所有数位均以最高有效位优先，并保留前导零。将 $M=b-1$ 写出，并对 $M$ 进行数位逐位取反操作。设

```math
\mathsf S=(W,Z,F,Y),\qquad\mathsf C=(V,D,E,H)
```

是两条有效的精确返回链，其位数为

```math
(\ell,\ell+1,\ell+1,\ell+2),\qquad
(m,m+1,m+1,m+2),\qquad\ell,m\ge1.
```

每条链分别满足来自 [原始插入证明](universal-core-insertions.zh-CN.md) 的相同四个方程。不假设词的相等性，也不假设 $\ell$ 和 $m$ 的相等性。对于任意整数 $r\ge0$，定义以下完整相位词。

| 阶段 | $\mathcal I_r(\mathsf S,\mathsf C)$ | $\mathcal {II}_r(\mathsf S,\mathsf C)$ |
| ---: | --- | --- |
| 0 | $W0^{r+1}\overline F M V0\overline F M^{r+1}W$ | $W0^{r+2}\overline W M E0\overline W M^{r+2}W$ |
| 1 | $ZM^r\overline Y D\overline Y0^rZ$ | $ZM^{r+1}\overline Z H\overline Z0^{r+1}Z$ |
| 2 | $F0^{r+1}\overline W M E0\overline W M^{r+1}F$ | $F0^{r+1}\overline F M V0\overline F M^{r+1}F$ |
| 3 | $YM^r\overline Z H\overline Z0^rY$ | $YM^r\overline Y D\overline Y0^rY$ |

在 $r=0$ 中允许空的连续段。如果 $N$ 表示 阶段 0 的位数，则每列中的四个位数为 $N,N+1,N+1,N+2$，其中

```math
\boxed{N_{\mathcal I}=4\ell+m+6+2r,\qquad
       N_{\mathcal {II}}=4\ell+m+7+2r.} \qquad\text{(1)}
```

**定理。** 每一列都构成一个有效的精确核心链：第四次算术运算产生 $M V_0 0$，其中 $V_0$ 是该列的 阶段 0 数位串。每一个中间宽度条件均被满足。

在第二步操作中，零相位的中间数位是内层像 $E$，而不是一个与内链无关的独立选择的数位串。这一区别解释了其在（1）式中的额外一位数。

## 2. 具有独立宽度幂的源缺陷

设定 $B=b^\ell$、 $Q=b^m$ 和 $u=b^r$。小写字母表示数位串的值；星号标注的字母表示其固定宽度的反转。定义外源缺陷

```math
\begin{aligned}
\varepsilon_1&=z-w-bw^*-M+B,\\
\varepsilon_2&=f-z-z^*-1,\\
\varepsilon_3&=y-f-bf^*-M+bB,\\
\varepsilon_4&=y+y^*+1-MbB-bw,
\end{aligned} \qquad\text{(2)}
```

以及独立的内部缺陷

```math
\begin{aligned}
\eta_1&=d-v-bv^*-M+Q,\\
\eta_2&=e-d-d^*-1,\\
\eta_3&=h-e-be^*-M+bQ,\\
\eta_4&=h+h^*+1-MbQ-bv.
\end{aligned} \qquad\text{(3)}
```

所给链路的有效性意味着所有八个缺陷消失。在形式计算中，保持所有二十个变量 $`b,B,Q,u,w,w^*,z,z^*,f,f^*,y,y^*,v,v^*,d,d^*,e,e^*,h,h^*`$ 独立。特别是，两个源宽度或连续段长度之间的任何实验关系不进入代数。

对于每个输出列，令 $`x_i,x_i^*`$ 为相位 $i$ 中的值及其反转值。定义其实际四个剩余类为

```math
\begin{aligned}
\Delta_0&=x_0+bx_0^*+M-b^N-x_1,\\
\Delta_1&=x_1+x_1^*+1-x_2,\\
\Delta_2&=x_2+bx_2^*+M-b^{N+1}-x_3,\\
\Delta_3&=x_3+x_3^*+1-Mb^{N+1}-bx_0.
\end{aligned} \qquad\text{(4)}
```

阶段 0 的幂分别是 $b^6B^4Qu^2$ 和 $b^7B^4Qu^2$。这使得每条中间方程中独立保留两个源宽度和连续段长度。

## 3. 连接计算与八个恒等式

对于一个数位串，存储其值、反转后的值和幂，记为 $`(a,a^*,p)`$。精确的操作是

```math
\begin{aligned}
(a,a^*,p)(c,c^*,q)&=(aq+c,\ c^*p+a^*,\ pq),\\
\overline{(a,a^*,p)}&=(p-1-a,\ p-1-a^*,\ p).
\end{aligned} \qquad\text{(5)}
```

运行三元组为 $0^r=(0,0,u)$ 和 $M^r=(u-1,u-1,u)$，该结果在 $r=0$ 处同样有效。长度为 $r+1$ 或 $r+2$ 的运行使用幂次 $bu$ 或 $b^2u$。因此，式 (5) 可直接从相位表获得每一个输出值、其反转以及位数。

收集到的系数是

```math
\begin{aligned}
\alpha&=b^6B^3Qu^2+1,\\
\beta&=b^4B^2Qu+bBu,\\
\gamma&=b^3B^2u,\\
\delta&=b^7B^3Qu^2-b^5B^2Qu-b^2Bu+1.
\end{aligned} \qquad\text{(6)}
```

例如，将 $\mathcal I_r$ 的 阶段 0 数位串拆分为其两个 $W$ 数位串、两个 $F$ 的补码、中心的 $V$ 以及最大连续段可得

```math
x_0=\alpha w-\beta f+\gamma v+C_I,\qquad
C_I=\beta(bB-1)+M\gamma Q+B(bu-1). \qquad\text{(7)}
```

第一个 $W$ 贡献 $b^6B^3Qu^2w$，最后一个 $W$ 贡献 $w$。两个互补系数分别为 $b^4B^2Qu$ 和 $bBu$，而中间数位的系数为 $b^3B^2u$。这些项解释了（7）式中的每一个系数。将字面段反转后得到

```math
x_0^*=\alpha w^*-\beta f^*+\gamma v^*+C_I^*,\qquad
C_I^*=\beta(bB-1)+(bu-1)b^5B^3Qu+Mb^2B^2u. \qquad\text{(8)}
```

对于第二个包装器，两个补码 $W$ 数位串与两个未补偿的 $W$ 数位串结合。其第一个值是

```math
\begin{aligned}
x_0&=\delta w+\gamma e+C_{II},\\
C_{II}&=(b^5B^2Qu+b^2Bu)(B-1)
              +Mb^4B^2Qu+B(b^2u-1).
\end{aligned} \qquad\text{(9)}
```

将（5）应用于其他行，并在（4）中合并项，可得第一个外壳的所有四个恒等式：

```math
\boxed{\begin{aligned}
\Delta_0&=-\alpha\varepsilon_1+\beta\varepsilon_3-\gamma\eta_1,\\
\Delta_1&=-\alpha\varepsilon_2-\beta\varepsilon_4-\gamma\eta_2,\\
\Delta_2&=b\beta\varepsilon_1-\alpha\varepsilon_3-\gamma\eta_3,\\
\Delta_3&=b\beta\varepsilon_2+\alpha\varepsilon_4+\gamma\eta_4.
\end{aligned}} \qquad\text{(10)}
```

第二个包装器对应的恒等式是

```math
\boxed{\begin{aligned}
\Delta_0&=-\delta\varepsilon_1-\gamma\eta_3,\\
\Delta_1&=-\delta\varepsilon_2+\gamma\eta_4,\\
\Delta_2&=-\delta\varepsilon_3-b\gamma\eta_1,\\
\Delta_3&=\delta\varepsilon_4-b\gamma\eta_2.
\end{aligned}} \qquad\text{(11)}
```

这些是在施加任何源方程之前成立的多项式恒等式。生成器比较二十变量自由环中的每一个系数。由于(2)--(3)恒为零，(10)--(11)证明(4)恒为零。

每一个显示的中间数位串都是有效数位与固定宽度补码的拼接，因此其值位于所声明的宽度区间内。残余标识将实际的算术结果与这些有效数位串按序对应起来。因此，该证明同时验证了部分映射的定义域以及最终的返回。它并不仅从最终等式中假设定义域的保持。

## 4. 与原始核心步进及早期插入的关系

如果 $\mathsf S=(W,Z,F,Y)$ 成立，其一核步移位为

```math
\Phi\mathsf S=(F,Y,MW0,0ZM). \qquad\text{(12)}
```

前两个方程对应于（12）式的最后两个源方程。对于 $G=MW0$，其值及其反转值分别为 $g=MbB+bw$ 和 $`g^*=bw^*+M`$。因此其下一个第一中间值是

```math
g+bg^*+M-b^2B=bz+M=\mathrm{val}(0ZM).
```

$0ZM$ 的反转值，在宽度 $\ell+3$ 上保留，为 $`Mb^2B+bz^*`$。因此其第二次操作得到

```math
bz+M+Mb^2B+bz^*+1=Mb^2B+bf=\mathrm{val}(MF0).
```

这证明了（12），包括其字面位数。它还确切地解释了早期插入如何融入新定理之中：

```math
I(\mathsf S)=\mathcal I_0(\mathsf S,\Phi\mathsf S),\qquad
II(\mathsf S)=\mathcal {II}_0(\mathsf S,\mathsf S). \qquad\text{(13)}
```

第一个使用内宽 $m=\ell+1$，第二个使用 $m=\ell$。因此两者都具有宽度 $5\ell+7$。相同的选取配合扩展 $r$ 时具有宽度 $5\ell+7+2r$。

更一般地，任一源本身都可能是之前某个有效构造的结果。例如，一个宽度为 $`\ell`$ 的外链和一个独立构造的宽度为 $`m`$ 的内链可以混合，而无需宽度相等的约束。本闭包定理并未声称任意源历史的单射性或可交换性。

## 5. 完整语法如何提出这些操作

对于三个 [共享的完整语言](shared-core-grammar.zh-CN.md)，该语法包含一个原始分支 $WaM\mathcal T aMW$，以及 $a=0\overline F$。其核心部分覆盖了所有的 $\mathcal T$，而不仅限于原始源像 $F$。这提示在第一次插入时应使内核独立。第二次插入则建议使用独立内核的像，从而导致其在相位表中交替出现 $E,H,V,D$。

辅助语法具有递归形式 $\mathcal R\supseteq 0\mathcal R M$。随后反复应用该语法激发了额外的外部 zero/maximum 运行。各阶段所需的运行长度不同；若在所有位置添加相同的运行，则无法表达正确的宽度。完整的阶段表是在声称任意运行之前推导得出的。

初始的算术探测检查了每个未扩展构造中保存的同底源链的 1,359 有序对。额外的运行长度探测也通过了。这些测试推动了形式计算；该定理源于（10）—（11），而非其有限范围。 [探索档案](../results/core_wrapper_exploration.json) 保留了导致这些恒等式的实际脚本和输出。

闭包定理即使在完整有用图不具有该语法的进制中也适用。反之，证明这些算子在特定进制中生成每一个核心需要独立的语言论论证。这种完备性在此并非通过成功生成一个有限列表来推导得出。

## 6. 实现与独立验证

其实现位于 [core_wrappers.py](../lychrelf/core_wrappers.py)。其公共函数验证数位和位数形状；调用者必须提供已满足算术源方程的链路。

```bash
python3 scripts/certify_core_wrappers.py
python3 scripts/validate_core_wrappers.py
python3 -m unittest tests.test_core_wrappers -v
```

[证书](../results/core_wrappers.json) 将 71 条现有的源链绑定在 13 进制中。所有 1,359 同进制有序对均使用两种包装器和扩展方式 $r=0,1,3$: 8,154 构造的链以及 32,616 算术转换进行测试。它还检验了 71 个原始移位和 (13) 中的所有 142 种特化形式。构造的数位串哈希将每条记录绑定，且在整个档案中不重复源数位串。

[独立验证者](../scripts/validate_core_wrappers.py) 不导入构造函数或生成多项式的代码。它首先将源链代入十二个独立变量，然后解析一个单独的字面量标记表。它通过反转标记顺序来构建反向词，并使用 radix-16 的单变量编码，在每次操作中均进行保守的次数检查。所有八个剩余类恒为零，其路径与缺陷分解不同。

对于每一对保存的数据，独立地重建数位串，验证其哈希值和位数，并通过逐列的加法和减法检查每一个操作。这审计了 1,741,596 构建的数位，并检查其与整个请求的 pair/kind/extension 群体的相等性，包括不存在重复或缺失的记录。结果存于 [验证记录](../results/core_wrapper_validation.json)。

五个测试包括无关的源宽度、嵌套源、二进制前导零核心、旧插入的精确恢复、两个形式化证明，以及拒绝一个改变的中间数位串。源进制范围保持不变；任意源宽度和连续段长度由多项式恒等式和数位域论证得出。
