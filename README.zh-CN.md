# LychrelF — Find Lychrel Number

[English](README.md) · **简体中文**

**Tab Ye · 寻找利克瑞尔数 · 初步研究成果**

把一个正整数的数位反转，再加上原数。不断重复，结果会不会始终避开回文数？LychrelF 在不同进制中寻找这样的整数，证明它们为何永远不会成为回文数，并研究十进制下能证明到哪一步。**十进制的 196 问题仍未解决。**

[**查看全部 222 个进制**](docs/bases.zh-CN.md) · [研究成果与证明](docs/results.zh-CN.md) · [复现验证](docs/verified/README.zh-CN.md) · [研究导航](docs/README.zh-CN.md) · [专题索引](docs/topics.zh-CN.md)

## 一个三进制利克瑞尔数

**★ Tab Ye** 在 LychrelF 中找到了下面这个 63 位三进制数。把它记作 $s$，其十进制值为 **381698223879930462812214215217**。

```text
100000010001120000000000100002202221112100220121122200120120100
```

用 $R_b(n)$ 表示将 $n$ 的 $b$ 进制数位反转后得到的整数，反转前不补零。一步反转相加记作 $T_b(n)=n+R_b(n)$。

从[一个 86 位的三进制数](docs/ternary-lychrel.zh-CN.md#1-用一串三进制数字证明永不回文) $W(0)$ 出发，在前七位之后插入 $k$ 个 0，在末七位之前插入 $k$ 个 2，得到 $W(k)$。起点 $s$ 经过 55 步到达 $W(5)$。此后每 20 步，两处各增加六位。

```math
T_3^{55}(s)=W(5),\qquad T_3^{20}(W(k))=W(k+6)\quad(k\ge 0).
```

前 55 步没有出现回文。接下来的 20 个阶段中，每个阶段都有一对固定的镜像数位，对所有 $k$ 都不相等。因此无论重复多少轮，轨道都不会经过回文数。 $s$ 是所有能避开回文并到达 $W(5)$ 的起点中最小的一个。三进制的全局最小值仍待确定。

[初等证明和 Python 短程序](docs/ternary-lychrel.zh-CN.md) · [Lean 定理](docs/verified/catalogue/Seeds11.lean#L32) · [前驱计算](docs/ordinary-ancestry.zh-CN.md)

## 哪些进制已经有实例？

**★** 标出 **Tab Ye 在 LychrelF 中找到的构造或取得的结果**。星号对应表中具体的贡献。部分进制此前已有其他实例，详见[前人工作](docs/bases.zh-CN.md#前人工作)。这里不主张全球首创。

| 进制 | 已取得的结果 |
|---|---|
| **3** | ★ 上面的 63 位起点，以及[无穷多条两两不相交的轨道](docs/ternary-lychrel.zh-CN.md#3-任意编码与不同的正向轨道)。 |
| **6** | ★ [两族用有限词编码的构造](docs/base6-orbits.zh-CN.md)。含非零符号的编码给出无穷多条两两不相交的轨道，且都与已有的六条轨道分离。 |
| **13** | ★ [四个双参数族](docs/base13-one-run.zh-CN.md)，并在单段相同数字增长的模型中，分类了最短周期 10 的情形。此前已知该进制存在利克瑞尔数。 |
| **197** | ★ 对每个 $m\ge0$，[二元编码](docs/base197-one-run.zh-CN.md)给出 $2^m$ 条两两不相交的轨道，起始位数均为 $378+470m$。每六步中间增加三位。 |
| **2076、3921、4501、9213** 等 | ★ [单段增长构造](docs/ordinary-one-run-families.zh-CN.md)覆盖 **200 个进制**，包括 4、13 和 197。在不超过十亿的进制中，[恰有 148 个](docs/lifted-one-overflow.zh-CN.md)允许这类三步返回，最小的是 3921。 |
| **950、1010、1106、1286、1502、1538、1634、2906、27026、4073906** | ★ [四步返回构造](docs/bases.zh-CN.md#四步返回构造)给出明确起点。其中 [4073906 进制的起点](docs/base4073906-shell-family.zh-CN.md)有 **1,583,958 位**。 |
| **所有 2 的正整数次幂** | 当 $b=2^m$ 且 $m\ge1$ 时，[五位起点](docs/power-entrance.zh-CN.md) $b^4+b^3-2$ 满足要求。项目证明了位数增长公式，并数出了能到达其第二次迭代值的所有正整数。 |
| **2、4、8、9、11、16、17、26、50、98、146** | 这些进制已有相关构造。项目给出了[已有实例的复核](docs/reference-proofs.zh-CN.md)、[成对增长构造](docs/paired-periods.zh-CN.md)和[四步返回族](docs/extended-base-shell-families.zh-CN.md)。★ 在 146 进制中还用[非对称构造](docs/base146-context-shell-families.zh-CN.md)得到了一个双参数族。 |

[进制表](docs/bases.zh-CN.md)按进制去重。**209 个进制**各有一个起点通过 Lean 与 Nanoda 核验，其中 **72 个是奇数进制**。另有 **13 个进制**由数位串恒等式和计算证书支持。关于 2 的幂的定理还覆盖表外无穷多个进制。[其他研究](docs/bases.zh-CN.md#前人工作)还报告了 **20、77、235、306、390、467** 进制的例子，未计入本表。

[VanLandingham 的定义](docs/positive-steps.zh-CN.md)从第一次相加后开始检查。严格定义也检查起点。表中所有起点同时满足两种定义。在四进制中，按前一种定义，最小值为 $255=3333_4$。严格定义下最小值是 **290 或 318**。对 290 的 [4,194,304 步检查](docs/verified/appendix-290/README.zh-CN.md)尚不足以确定答案。

另外，[一步回文判据](docs/verified/appendix-hit/README.zh-CN.md)形式化了适用于三进制及以上的已知规则，并处理了二进制特例。[七位目标的全部前驱](docs/results.zh-CN.md#七位目标的全部前驱)给出了能到达指定数的所有正整数。十进制目标为 **1,098,900**，连同目标本身共有 921 个起点，全部在 13 步内出现回文。

## 十进制已经证明了什么？

遇到回文后继续反转相加。对所有正整数，前十二次出现回文各自最早可能的步数如下。项目还给出了[达到各项最早时间的所有起点](docs/verified/appendix-middle/README.zh-CN.md)。

| 第几次回文 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | **12** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 从第 1 步算起 | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 11 | 12 | 16 | 18 | **53** |
| 包含第 0 步 | 0 | 1 | 2 | 3 | 5 | 7 | 9 | 10 | 11 | 15 | 17 | **52** |

- **第十二次回文**的[等号条件](docs/verified/appendix-exact/README.zh-CN.md)很直观。第一个被检查的数必须由一个或多个 `10001` 组成，相邻两块之间恰好有 19 个零，或至少有 21 个零。间隔 20 个零不行。单独一块也可以，例如 `10000 → 10001`。
- **回文频率**满足 $7H(n,t)\le t+59$，其中 $H(n,t)$ 统计前 $t$ 次相加的结果中有多少个回文。若计入起点，常数改为 60。[两个常数都无法再降低](docs/verified/appendix-seventh/README.zh-CN.md)。[针对 196 的界](docs/verified/appendix-orbit/README.zh-CN.md)仍允许将来首次出现回文。
- **搜索范围**方面，若固定两端，只让中间一段相同的数字增长，则返回周期在[十进制中至少为 52，六进制中至少为 56](docs/verified/appendix-frontier/README.zh-CN.md)。其他轨道结构仍有可能。
- **算术张量几何（ATG）**。从第 1 步开始计数时，对 256 位输入判定能否达到第十二次回文的最早时间，按自然顺序从中间切分的矩阵秩是 120,828。[将镜像数位成对读取](docs/verified/appendix-paired/README.zh-CN.md)后，对任意位数和任意切分位置，秩都不超过 28。

## 如何复现？

在仓库根目录使用 Python 3.11 或更高版本，依次验证三进制构造、输出选定的三进制起点、检查目录中的全部 231 个见证。

```sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/ordinary_catalog.py --base 3
python3 -B scripts/ordinary_catalog.py
```

用 [xmake](xmake.lua)、GCC、OpenMP 和 GMP 构建 [C++20 搜索程序](docs/native-search.zh-CN.md)。Python 负责调度实验和独立核验算术。以下命令复现扫描器测试。

~~~sh
xmake -j4
xmake test
python3 -B scripts/replay_ordinary.py --bin-dir build/native --groups scan
~~~

[验证指南](docs/verified/README.zh-CN.md)列出了经 Lean 和 Nanoda 核验的 **562 项具名结果**、另外 209 个具体起点的定理，以及形式化证明之外的计算。

## 引用与研究范围

**Tab Ye.** *LychrelF — Find Lychrel Number*. 初步研究，2026 年 12 月。[已归档的证明版本](https://archive.softwareheritage.org/swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/) · [归档记录](docs/submission-status.md) · [许可证](LICENSE)

OpenAI Codex 协助了数学研究、软件开发、形式化证明、验证与写作。成果尚未经同行评审。
