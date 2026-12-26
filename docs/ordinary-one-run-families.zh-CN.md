# 有普通利克瑞尔数族的 200 个进制

[English](ordinary-one-run-families.md) · **简体中文** · [专题索引](topics.zh-CN.md)

[所有进制和信用](bases.zh-CN.md) · [证明方法](catalogue-lean.zh-CN.md) · [周期界限](verified/appendix-frontier/README.zh-CN.md)

本集合提供了在 **200 个不同的整数进制** 中的一族可复现的实例，包括 **68 个奇数进制**。其中最小的奇进制为 13。每个条目均证明了无穷多个正整数在时间零时不会达到回文数，且其证明仅使用普通的数位反转与加法运算。无需借助辅助的动力系统即可陈述或验证一个正例。

该目录汇集了若干具有不同覆盖范围的搜索结果。它并未对所有进制或所有可能的增长类型进行分类。未提出任何优先权主张。特别是，它并未判定 196 或任何其他十进制整数是否为利克瑞尔数。

## 1. 尝试一个完整示例

在 **4501 进制** 中插入 $k$ 个 1500 数位的副本，位于这两行之间，按最高数位优先读取。

    35 3934 1457 3456 2966 1476 2942 1535
    1535 2942 1475 2965 3457 1457 3933 35

将该数写作 $W(k)$。然后对每一个 $k\ge0$ 写出 $T^8 W(k)=W(k+1)$，且八个阶段均不能是回文数。一个 [独立整数证明](one-overflow-census.zh-CN.md#1-一个独立的-16-位数字示例) 可以嵌入一个简短的 Python 程序中。 [9213 进制 例子](one-run-period-three.zh-CN.md#1-一个-18-位数字的例子及一个初等证明) 每次返回仅需三次加法。

列出所有进制，生成示例，打印另一个示例的一个周期，或选择一个二进制轨道代码，分别地。

```sh
python3 -B scripts/one_run_catalog.py
python3 -B scripts/one_run_catalog.py 4501 --short
python3 -B scripts/one_run_catalog.py 9213 --short -k 0 --phases
python3 -B scripts/lifted_orbit.py 608818487 0101
```

输出列表中的所有条目均以十进制整数形式表示为 **数位**。不包含 `--short` 的情况下，每个选定起点的第一个数位均为一。运行从中点开始。 `--short` 选项专用于增长一的情况，且从移除两个中间副本的下一阶段开始。

## 2. 覆盖

| 选定周期 | 增长量 | 进制 | 来源 |
| ---: | ---: | ---: | --- |
| 3 | 1 | 148 | [十亿进制普查](lifted-one-overflow.zh-CN.md) |
| 4 | 1 | 5 | [所有进制至 100,001](period-four.zh-CN.md) |
| 4 | 2 | 25 | [所有进制至 100,001](period-four.zh-CN.md) |
| 5 | 1 | 12 | [十亿进制单溢出普查](lifted-one-overflow.zh-CN.md) |
| 6 | 1 | 4 | [单溢出普查](one-overflow-census.zh-CN.md) 和一个 [独立见证](../results/one_run_additional_seeds.json) 在进制 228826 中 |
| 6 | 3 | 2 | [四进制与 197 进制](short-period-minima.zh-CN.md) |
| 7 | 1 | 1 | [所有增长速率的最小值](period-seven.zh-CN.md) |
| 8 | 1 | 2 | [单溢出普查](one-overflow-census.zh-CN.md) |
| 10 | 3 | 1 | [13 进制](base13-one-run.zh-CN.md) |

[生成器](../scripts/one_run_catalog.py) 为每种进制选择一个见证值。宽度较短的优先。当存在并列时，首先依据首位数，再依据输入顺序进行判定。进制 228826 的见证值来自一次正向搜索，且其排除声明仅限于所报告的普查结果。多个进制允许比其选定条目更为丰富的家族结构。

* [13 进制](base13-one-run.zh-CN.md) 有四个分支，包含两个任意整数参数，并已验证一个 101 位数的入口。
* [197 进制](base197-one-run.zh-CN.md) 编码每一个有限二进制数位串，并具有一个已验证的 369 位数入口。从 `01` 和 `10` 中选取 $m$ 对可得到在每个固定 $m$ 处的 $2^m$ 个不相交轨道。
* [五十个进一步的二进制码](lifted-languages.zh-CN.md) 在增长一型搜索中将不相交的轨道分开。所有在三个素周期内的 161 个有用图都在那里被分类。
* [重数](one-run-multiplicity.zh-CN.md) 给出了每种选定进制中 $D$ 位利克瑞尔数的个数的一个阶下界，即阶为 $(b+1)^{D/2}$。它允许合并轨道上的整数。参见 [在 13 和 197 进制下更强的界限](odd-one-run-counts.zh-CN.md)。

## 3. 为何有限检验可证明无限轨道

设 $b,p,g,w,d$ 和 $a$ 为进制、周期、总增长量、每侧的共同位数、中位数和起点。设定

    A(k) = a[:w] + [d]*k + a[w:].

对于每个阶段 $i$，取来自 $A(0)$ 的数位串，并在相同切点处插入 $k$ 个 $d_i=2^i d$ 模 $b-1$ 的副本。已存在的中间部分长度等于前一次溢出的数目。 [整数验证器](../scripts/verify_short_periods.py) 检查该中间部分、精确的阶段长度以及 $k=0$ 和 $k=1$ 的身份，包括返回到 $A(g)$ 和 $A(g+1)$ 的情况。此外，它还要求在每个阶段的外层 $w$ 对中存在一个固定的相反不匹配。

所提出的相位词的值及其固定宽度的反转形式均为 $\alpha b^k+\beta$。插入的运行部分的贡献为固定位置乘子乘以 $d_i(b^k-1)/(b-1)$，而更显著的部分获得因子 $b^k$。在完全反转整个词之后，同样的论证仍然成立，即使反转中初始存在零数位。在 $k=0$ 和 $k=1$ 处两个此类表达式的相等性意味着对每一个 $k$ 都有相等性。不匹配项始终保留在固定的外侧位置。归纳法证明

```math
T^p A(k)=A(k+g)
```

没有在任何时刻出现回文数。这一准则可以从单个起点进行检查而无需重复搜索。对于长数位串，验证器通过列方式计算候选和，并将其与通过平衡评估得到的精确整数和进行比较。

[运输检查](one-run-transport.zh-CN.md) 独立地恢复了字面意义上的进位，包括中性行。要复算所有选定的例子及多重性控制，使用

```sh
python3 -B scripts/verify_one_run_transport.py
python3 -B scripts/verify_one_run_multiplicity.py
python3 -B -m unittest tests.test_short_periods.ShortReturnTests.test_catalogue_interpolation
```

## 4. 排除与开放问题

最小可能的周期和进制仅在具有固定有限端点的返回过程中被证明，且 **一个** 具有恒定的连续段。

| 周期 | 最小进制 |
| ---: | ---: |
| 1 或 2 | 不可能 |
| 3 | 3921 |
| 4 | 2076 |
| 5 | 1634662 |
| 6 | 4 |
| 7 | 5348360272 |

见 [短周期证明](short-period-minima.zh-CN.md) 和 [七周期扩展](period-seven.zh-CN.md)。在宽度和任意周期下，最小进制为 [3921](one-overflow-census.zh-CN.md)。在每个固定周期下，允许增长一的进制集合为 [自然密度为零](one-overflow-density.zh-CN.md)。这些集合的无穷性仍为开放问题。当宽度和周期均固定时， [位数定理](one-run-base-bound.zh-CN.md) 使进制范围变为有限。

在六进制和十进制中，最小可能的周期至少为 48。 [两个前沿计算](one-run-frontiers.zh-CN.md) 支持任意宽度。这些结果并未排除更大的周期或其他类型的内部结构。
