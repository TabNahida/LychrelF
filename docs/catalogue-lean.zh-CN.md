# 209 个进制中经机器核验的实例

[English](catalogue-lean.md) · **简体中文** · [专题索引](topics.zh-CN.md)

[按进制浏览](bases.zh-CN.md#经内核核验的起点) · [其他构造](bases.zh-CN.md#四步返回构造) · [验证指南](verified/README.zh-CN.md)

[索引](../results/ordinary_catalog.json) 从 209 个不同的整数进制中各选出一个普通利克瑞尔数，其中有 72 个奇数进制。这些正整数从第 0 步起的反转相加轨道始终不出现回文。由 [`VanLandingham.of_strict`](positive-steps.zh-CN.md) 可知，所有结果在从第 1 步开始检查的约定下也都成立。下表按构造方法列出所选起点的来源。

| 构造方法 | 进制 | Lean 编码 |
| --- | ---: | --- |
| 单个常值段增长 | 200 | 两个相同的连续段，必要时将原周期重复两遍 |
| 中心固定的成对连续段 | 6 | 3、6、8、9、11、16 进制 |
| 已有的仿射实例 | 3 | 2、17、26 进制 |

[内核核验报告](../results/catalogue_lean.json) 对应的恰好是这 209 个起点。Python 索引还核查了同一进制中的其他实例，共有 231 个见证。所选的 209 个起点合计 502,329 位，最长的一个是 59,576 进制下的 91,374 位数。本目录不主张穷尽所有实例、享有发现优先权或给出全局最小值。目录中没有十进制。另见 [关于 2 的幂进制的证明](power-entrance.zh-CN.md)，其中一个公式覆盖无穷多个进制。

## 如何查阅和复现

* 三进制所选的起点用十进制表示为 **381698223879930462812214215217**。经过 55 次相加，它进入一个包含 20 个阶段的数族，每次返回增加 12 位。 [算术接口](formal-suite.zh-CN.md) 还给出了同一起点的另一份证明，以及三进制和六进制中互不相交的轨道和定量界。
* 在仓库中可直接查看 [数位表](verified/catalogue/starts.tsv)。证明包内的同一文件位于 `catalogue/starts.tsv`。每一行先以十进制写出进制数，再用制表符隔开，随后从高位到低位用逗号分隔各个数位，每个数位也都用十进制表示。 [读取程序](../scripts/catalogue_digits.py) 会将每个起点与索引逐一比对。例如，在仓库根目录运行 `python3 -B scripts/catalogue_digits.py docs/verified/catalogue/starts.tsv --base 3`。
* 在完整的研究树中， `python3 -B scripts/ordinary_catalog.py --base 3` 检查原始见证并打印选定的数位。 `python3 -B scripts/catalogue_digits.py build/release/catalogue/starts.tsv --make` 生成完整文本文件。

## 为何检视足以

写一个相位为 $`X\,r^k\,Z\,s^k\,Y`$，其中这里的指数表示数位重复。末尾词具有相同的正宽度 $w$。固定中段的宽度为 $l$，可以为空。允许编码中段和后缀前导零。保持这些宽度在证书中。非零前导数位和 $X\ne\mathrm{rev}_w(Y)$ 保证了规范性，并在每个参数 $k\ge0$ 处产生不匹配。

放置 $u=b^k-1$, $B=b^w$, $C=b^l$, $v=(b-1)(XC+Z)$ 和 $h=((b-1)X+r)C$，现在使用固定数位串的整数值。将相位的值乘以 $b-1$ 得到
```math
vB+(b-1)Y+(v+h+s)Bu+hBu^2 .
```
交换连续段并反转固定数位串得到反转值的相同公式。递归地将一个块分成两半，可在指定宽度下实现反转。对全零块进行填充至 2 的幂次，再移除填充也有效。 [lean 模块](../formal/RunCertificate.lean) 验证了这些事实，并将结果与普通除法及余数联系起来。

将两个系数三元组相加，并与下一阶段进行比较。在闭合边沿处，将 $k$ 增加 $a$，代入 $u\mapsto b^a u+(b^a-1)$。因此，该恒等式对每一个 $k$ 都成立，包括零。定理 `RunCertificate.traverse` 传播真正的整数加法以及每一处不匹配，贯穿一个完整周期。 `RunCertificate.checked` 无限次迭代这一论证。 `RunCertificate.prior` 添加一个有限的初始步骤，并对其自身的非回文数及和进行检查。在一个单连续段的例子中，每周期增长奇数个数位时，两个相同的插入可以表示经过两个周期后的偶数增长。

在进制 $b$ 中，最终定理的名称为 `Catalogue.base`，后接十进制及结论 `Coded.Lychrel (b := b) (by decide) n`，其中包含具体的整数 $n$。 [字面阅读者](../formal/HexLiteral.lean) 将大数转换为 Lean 的自然数字面量。导出的证明不依赖于字面量读取器。一个独立的 [Python 检查](../scripts/verify_catalogue_export.py) 读取导出的应用树，验证谓词以及两个数值，通过除法恢复每一位数字，并将逗号分隔的数字的规范长度与 SHA-256 与索引进行比较。这可以防止对错误输入证明关于真命题的陈述。

## 复算

使用 Python 3.10 或更高版本，并搭配已安装的 elan 工具链 `leanprover/lean4:v4.35.0`，包含 `leanchecker`、 `leanexport` 和 `nanoda_bin` 0.4.19。无需 Mathlib 或原生求值预言机。从证明归档根目录出发，以下检查操作于现有导出内容，然后从生成的源文件中重新构建它们。

~~~sh
python3 -I -B scripts/verify_catalogue_export.py --saved catalogue
python3 -I -B scripts/verify_catalogue_export.py --rebuild catalogue
~~~

从完整的源码存档或工作树中，也可以根据底层算术数据重新生成所有批次。

~~~sh
python3 -I -B scripts/verify_catalogue_export.py --keep build/release/catalogue
~~~

每种模式均与相同的报告进行比较。每个批次由 Lean 和 Nanoda 检查，仅允许使用 `propext`、 `Classical.choice` 和 `Quot.sound`。在 12 个临时负对照中，每个批次的某个种子的证明被替换为一个排序。两个检查器都必须拒绝该操作。各批次之间存在依赖关系，因此对声明计数求和会重复计算共享的引理。使用默认的单个工作线程以减少内存使用。在内存充足的情况下， `--workers 3` 可并发处理独立的批次。

## 来源

早期构造包括 [Brockhaus 关于二进制 22](https://oeis.org/A058042/a058042.txt)、 [大卫·塞尔的例子](https://www.mathpages.com/home/dseal.htm)、 [六进制家族](https://doi.org/10.5281/zenodo.24706997) 和 [自相似循环软件](https://doi.org/10.5281/zenodo.25300068)。两个未修改的六进制家族，其中不含非零码符号，符合早期的六进制轨迹。不相交轨道结果使用任意有限码，包括非零符号。完整源代码包包含 `docs/release-evidence.md` 中的比较。形式化检查涉及所命名结果的数学有效性。它们无法证明作者身份、新颖性或同行评审。
