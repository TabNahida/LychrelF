# LychrelF — Find Lychrel Number

[English](README.md) · **简体中文**

**Tab Ye · 寻找利克瑞尔数 · 初步研究成果**

把一个正整数的数位反转，再加上原数。不断重复，结果会不会始终避开回文数？LychrelF 在不同进制中寻找这样的整数，证明它们为何永远不会成为回文数，并研究十进制下能证明到哪一步。**十进制的 196 问题仍未解决。**

[**全部 674 个进制**](docs/bases.zh-CN.md) · [十进制纪录](#十进制已经证明了什么) · [衍生研究](#衍生研究) · [成果与证明](docs/results.zh-CN.md) · [复现验证](docs/verified/README.zh-CN.md) · [研究导航](docs/README.zh-CN.md) · [专题索引](docs/topics.zh-CN.md)

## 一个五进制利克瑞尔数

**★ Tab Ye · LychrelF。** **从 1,589 位起，每种长度**都有五进制利克瑞尔数。
取[这两个 1,589 位数中的第一个](results/quinary_heads.txt#L1)，记为 $u$。
把[第一行的 1,622 个数码](results/quinary_digits.txt)切成长度为 623、376、623 的三段 $X,M,Y$。
在两个切口分别插入 $k$ 个四和 $k$ 个零，所得数记为 $W_5(k)$。记进制 $b$ 下的一次反转相加为 $T_b$。

```math
W_5(k)=X\,4^k M\,0^k Y,\qquad
T_5^{69}(u)=W_5(0),\qquad T_5^{22}(W_5(k))=W_5(k+5).
```

前 69 次相加都避开了回文。此后无论 $k$ 多大，每个相位在最外六对数码中总有一对不同。
可用[一段 Python 短程序复核证明](docs/quinary.zh-CN.md)，也可直接看 [Lean 定理](formal/QuinaryHeads.lean#L33)。
这条轨道[首次达到各个位数的步数](docs/quinary.zh-CN.md#2-位数步数和结论范围)已经精确确定。五进制的全局最小值仍然未知。

| 五进制中统计什么？ | 结果 |
|---|---|
| [另一个 1,592 位的数](results/quinary_earlier.txt)在第 14 步到达的[目标的全部祖先](docs/quinary-basin.zh-CN.md) | 仅 1,592 位就超过 $5.74\times10^{569}$ 个。全部正步祖先都在 1,592 至 1,597 位之间，至多 14 步到达。 |
| [此前的 1,595 位实例](results/quinary_short.txt)对应的[一步汇合](docs/quinary-fibers.zh-CN.md) | 它的第一步结果恰有 $2^{525}3^{205}5^{153}$ 个正步祖先，都是自身没有前驱的严格利克瑞尔数。 |
| 每个输入位数 $D\ge1589$ 下的[无前驱起点与一步像](docs/quinary-mass.zh-CN.md) | 没有前驱的严格实例超过 $3.65^{D-625}$ 个，第一次相加的不同结果超过 $2.21^{D-1050}$ 个。每个结果的所有正步祖先都只需一步就到达。 |
| [永不相交的轨道数](docs/quinary-orbits.zh-CN.md) | 3,000 位起点至少给出 **100,017,707,001,094** 条，已有 Lean 证明。合并十二条路径的独立有限证书把下界提高到 **100,017,707,237,414** 条。 |
| 以后再也不会产生回文的[回文起点](docs/quinary-palindromes.zh-CN.md) | 有 1,619、1,706、2,542 位的实例，还覆盖从 1,729 位起的每种长度。 |
| [判定需要多少内存](docs/lychrel-intersection.zh-CN.md) | 对 $D\ge1745$ 位的输入，从左向右读数的确定性自动机至少需要 $2^{\lfloor(D-1745)/12\rfloor}$ 个状态。 |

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
| **5** | ★ [八个返回族](docs/quinary.zh-CN.md)。允许任意多个数码块增长时，[最短返回](docs/word-exterior.zh-CN.md)需要 22 步。三进制则需要 20 步。 |
| **6** | ★ [两族用有限词编码的构造](docs/base6-orbits.zh-CN.md)。含非零符号的编码给出无穷多条两两不相交的轨道，且都与已有的六条轨道分离。 |
| **9** | ★ 1,000 位的起点至少给出 [394,408,042,824 条互不相交的轨道](docs/nine-word.zh-CN.md)。九进制的存在性此前已知。 |
| **13** | ★ [四个双参数族](docs/base13-one-run.zh-CN.md)，并在单段相同数字增长的模型中，分类了最短周期 10 的情形。此前已知该进制存在利克瑞尔数。 |
| **8762、22242、29754、42626、63870、90866** | ★ [六个严格利克瑞尔数](docs/broad-centers.zh-CN.md)，分别有 268,848、87,664、129,318、28,180、114,802、71,686 位。各进制从这一位数起，每个位数都有两条互不相交的轨道。 |
| **17666** | ★ [33078 位严格利克瑞尔数](docs/center-branches.zh-CN.md)，每八步增长四位。从这个长度起每个位数都有两条互不相交的轨道。同一方法将 5954 进制从 7768 位起的下界提高到四条。 |
| **5954** | ★ [两条轨道从 6155 位开始，永不相交](docs/deep-centers.zh-CN.md)。两个起点都没有前驱，分别在第 5 步、第 9 步进入每八步增长四位的数族。 |
| **1045、2889** | ★ [两个奇数进制各有两条互不相交的轨道](docs/eight-examples.zh-CN.md)，分别从 2646 位、859 位起，每八步增长两位。在 3000 位时分别至少有 2482 条、109972 条互不相交的轨道。 |
| **1446、1794、3702** | ★ [重复字增长模型的最短回归](docs/center-powers.zh-CN.md)依次为 10、8、8 步，三个起点分别有 464、4012、5552 位。截至 100001 进制，恰有 182 个进制能在七步内实现回归。 |
| **8、20、1045、2313、2889、4501** 等 15 个进制 | ★ [8191 以内恰有 65 个进制](docs/eight-returns.zh-CN.md)允许任意多块同步增长的八步回归。其中 15 个进制的最短回归是八步。 |
| **254603、311947、353219、423987、497201** 和 117 个偶数进制 | ★ [四步普查续表](docs/bases.zh-CN.md#四步普查续表)新增 122 个进制。从 2 到 500001 进制，恰有 [419 个进制](docs/four-extension.zh-CN.md)满足四步重复字增长恒等式。 |
| **109803、144001、182251、225003、229501、232427、243201** 和 114 个偶数进制 | ★ 这七个奇数进制包含在[新增的 121 个进制](docs/bases.zh-CN.md#四步普查)中。允许任意多个数块增长时，[到 250001 进制为止恰有 289 个进制](docs/four-survey.zh-CN.md)能四步回归。利用[数位打包](docs/packed-digits.zh-CN.md)，两个内核复核了本批全部 127 个起点。 |
| **114、126、242、834** 和 **668、1172、10113、33473** | ★ [新增八个进制](docs/short-cycles.zh-CN.md)。前四个进制每八步增长四位，且各有两条不相交的轨道。后四个进制每六步增长两位。允许任意多个数块同时增长时，[到 100001 进制为止恰有 16 个进制](docs/six-returns.zh-CN.md)能六步回归。 |
| **295、619、2603、2993** 等 | ★ 成对增长构造为索引[另增 125 个进制](docs/bases.zh-CN.md#五进制与其他成对增长构造)，其中六个已有公开实例。295 是[七步返回的最小进制](docs/word-returns.zh-CN.md)，且有两族永不汇合。 |
| **197** | ★ 对每个 $m\ge0$，[二元编码](docs/base197-one-run.zh-CN.md)给出 $2^m$ 条两两不相交的轨道，起始位数均为 $378+470m$。每六步中间增加三位。[516 位和 716 位起点](docs/triple-197.zh-CN.md)则增长非常数三位块。两类构造合计在 3,000 位时给出至少 **3,432,428** 条不相交轨道。 |
| **426、802、2313、21387、95660** 等 | ★ [新增 62 个进制](docs/bases.zh-CN.md#新增的内核核验起点)，其中 33 个为奇数进制。中央一段相同数码增长时，[八步、九步和十步返回的最小进制](docs/return-minima.zh-CN.md)分别为 **426、3921 和 13**。 |
| **15718074、134216195、146866329** | ★ 在十亿以内的进制中，[九步只增长一位的单段返回](results/nine_census.json)恰好出现在这三个进制，起点分别有 24,030、238 和 22,362 位。 |
| **2076、3921、4501、9213** 等 | ★ [原目录中的单段增长构造](docs/ordinary-one-run-families.zh-CN.md)覆盖 **200 个进制**，包括 4、13 和 197。在不超过十亿的进制中，[恰有 148 个](docs/lifted-one-overflow.zh-CN.md)允许这类三步返回，最小的是 3921。 |
| **950、1010、1106、1286、1502、1538、1634、2906、27026、4073906** | ★ [四步返回构造](docs/bases.zh-CN.md#四步返回构造)给出明确起点。其中 [4073906 进制的起点](docs/base4073906-shell-family.zh-CN.md)有 **1,583,958 位**。 |
| **所有 2 的正整数次幂** | 当 $b=2^m$ 且 $m\ge1$ 时，[五位起点](docs/power-entrance.zh-CN.md) $b^4+b^3-2$ 满足要求。项目证明了位数增长公式，并数出了能到达其第二次迭代值的所有正整数。 |
| **2、4、8、9、11、16、17、26、50、98、146** | 这些进制已有相关构造。项目给出了[已有实例的复核](docs/reference-proofs.zh-CN.md)、[成对增长构造](docs/paired-periods.zh-CN.md)和[四步返回族](docs/extended-base-shell-families.zh-CN.md)。★ 在 146 进制中还用[非对称构造](docs/base146-context-shell-families.zh-CN.md)得到了一个双参数族。 |

[进制表](docs/bases.zh-CN.md)按进制去重。**674 个进制**各有一个具体起点通过 Lean 与 Nanoda 核验，其中 **137 个是奇数进制**。关于 2 的幂的定理还覆盖表外无穷多个进制。[前人工作](docs/bases.zh-CN.md#前人工作)包括 **20、77、235、306、390、467** 进制已有的实例。

[VanLandingham 的定义](docs/positive-steps.zh-CN.md)从第一次相加后开始检查。严格定义也检查起点。表中所有起点同时满足两种定义。在四进制中，按前一种定义，最小值为 $255=3333_4$。严格定义下最小值是 **290 或 318**。对 290 的 [4,194,304 步检查](docs/verified/appendix-290/README.zh-CN.md)尚不足以确定答案。

## 一个数的首尾能重现多少次？

**★ Tab Ye · LychrelF。** 七进制的前 42 步里，首尾各 3,161 位能同时重现的步数恰好是 **2 或 3 的倍数**。
[少要求一位](docs/seven-matches.zh-CN.md)，41 步也能做到。但这 42 步里，[所有重复段都增长的返回](docs/seven-returns.zh-CN.md)均已排除。七进制利克瑞尔数是否存在仍然未知。

[一般判据](docs/end-recurrence.zh-CN.md)表明，只要首尾可以吻合任意多位，就可以让同一个数按指定间隔重现这些数位任意多轮。
例如有一个 6,116 位的十进制整数，直到第 11,000 步，每隔 11 步首尾各 1,029 位就同时重现，期间没有回文。每一轮都会消耗中间的一段数位。

## 十进制已经证明了什么？

遇到回文后继续反转相加。下表每一列都在所有正整数起点中独立求最早步数。[达到各项纪录的起点](docs/verified/appendix-middle/README.zh-CN.md)可以不同。

| 第几次回文 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | **12** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 从第 1 步算起 | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 11 | 12 | 16 | 18 | **53** |
| 包含第 0 步 | 0 | 1 | 2 | 3 | 5 | 7 | 9 | 10 | 11 | 15 | 17 | **52** |

- **第十二次回文**的[等号条件](docs/verified/appendix-exact/README.zh-CN.md)取决于第一个被检查的数。它必须整体为回文，由一个或多个 `10001` 组成，相邻两块之间恰好有 19 个零，或至少有 21 个零。间隔 20 个零不行。单独一块也可以，例如 `10000 → 10001`。
- **第十三次回文**至少要等到第 **97** 步。任意连续 96 项至多有 12 个回文。第 97 步能否达到仍未确定。
- **回文频率**满足 $11H(n,t)\le t+103$，其中 $H(n,t)$ 统计前 $t$ 次相加的结果中有多少个回文。若计入起点，常数改为 104。[这两项新界的计算证书](docs/decimal-window.zh-CN.md)由独立的 C++ 程序核对。两个加法常数都无法再降低。更早的 [七分之一上界](docs/verified/appendix-seventh/README.zh-CN.md)另有形式化证明。
- **196 的轨道**有一条对所有步数都成立的限制。设相加 $t$ 次后比起点多了 $g$ 位，则 $2g>t$ [仅在第 9 步成立](docs/verified/appendix-orbit/README.zh-CN.md#196-轨道)。如果将来出现回文，那一步必须满足 $2g<t$。当 $t\ge10000$ 时，另有 $11H(196,t)+9975\le t$。这仍未判定回文是否会出现。
- **首尾重现。** 当 $1\le p\le47$ 时，首尾各 21145 位同时重现的充要条件是 $p$ 为 8、11 或 12 的倍数。[门槛不可降低](docs/decimal-depth.zh-CN.md)。一个 [42340 位起点](results/decimal_21144.txt)在第 34 步重现首尾各 21144 位。若只考察[前 33 步](docs/decimal-ends.zh-CN.md)，435 位就够了。
- **增长词返回。** 47 步内出现上述深度的重合时，最外侧至少 3429 对已经[每隔 8、11 或 12 步重现](docs/decimal-circuits.zh-CN.md)。无论允许多少个重复增长的数位块，47 步内都无法形成完整返回。
- **重合期间的回文。** 在前 47 步中，若[最外 28 对数位和重合](docs/decimal-palindrome.zh-CN.md)，区间内就没有回文。减至 27 对时，[63 位及所有至少 65 位的长度](docs/decimal-spacing.zh-CN.md)都有反例，且一律在第 27 步经过回文、第 40 步重现。
- **每八步回归。** 每隔八步检查原数左右两半是否重现，忽略奇数位的正中一位。[偶数位最多连续 10 轮，奇数位最多连续 18 轮](docs/decimal-insertions.zh-CN.md)。从 386 位起，每个偶数位宽恰好能在中央插入 560 种四位串。对 400 位起点，[外段数位和检验](docs/decimal-streams.zh-CN.md)可保证超过 $1.36\times10^{171}$ 个到第 254 步都没有回文。
- **末尾补零。** [完整分类](docs/decimal-tenfold.zh-CN.md)表明， $T^j(x)=10x$ 只可能在 $j=1$ 或 $j=2$ 时成立。两步的最小起点是 `11350458864954`，200 位时恰有 693,388,850 个。[所有位数的两步起点](docs/tenfold-steps.zh-CN.md)在前 100 步都没有回文。两类合在一起，200 位时[最大展平秩](docs/tenfold-rank.zh-CN.md)从按通常顺序的 218,922,995,835,248,557,876 降到按两端配对的 18。
- **其他短间隔。** [前十二步的两半重现分类](docs/decimal-halves.zh-CN.md)表明，间隔 11 步时只有 2,820 个起点，最长 115 位。间隔 12 步时有 39 个无穷族。从 136 位起，偶数位宽恰在除以 6 余 2 时有解，唯一的解在中央插入 `747`。
- **全九数。** 从 $D\ge4$ 个九组成的数出发，[再次出现回文](docs/maximal-repdigits.zh-CN.md)至少需要 $2D+10000$ 步。999 则恰好等待 16 步。

## 衍生研究

找到许多起点，究竟意味着找到了多少条不同的轨道？十进制的 `56` 和 `65` 只走一步就会[合并到回文数 `121`](docs/verified/appendix-hit/README.zh-CN.md)。在六进制中，[轨道计数证明](docs/formal-suite.zh-CN.md#同长度下的认证计数)给出了 **2,149,991,425 条两两不相交的利克瑞尔数轨道**，起点都是 200 位数。即使允许两条轨道各走不同的步数，它们也不会相遇。

| 研究问题 | 主要结论 |
|---|---|
| 一种构造能否产生很多互不相交的轨道？ | [两种延长方式](docs/switch-codes.zh-CN.md)已经在 148 个进制的 178 个返回上核验。对每个 2 的幂进制，200 位起点至少给出 **267,347,509,271** 条轨道。 |
| 不同长度的中心能一起用吗？ | 在 5954 进制中[混用四种中心](docs/mixed-centers.zh-CN.md)，40,000 位时至少有 **495,349,473,100** 条互不相交的轨道。126 进制用两种中心，1,000 位时就有 **171,022** 条。 |
| 能精确预测两条轨道何时会合吗？ | 对所有二次幂进制，[分段构造](docs/power-cuts.zh-CN.md)给出[相交判据和首次会合时间](docs/cut-meetings.zh-CN.md)。这族数在 200 位时分为[**5,247,838,801,737,110,643 个互不相交的轨道类**](docs/cut-counts.zh-CN.md)。类数与最迟会合界均经 Lean 验证。 |
| 一个等式能否证明永不回文？ | 在 $b=2^r$ 进制下，若 $D$ 位数 $x$ 满足 $D\ge4$ 且 $T^{2r+2}(x)=bx+(b^2-1)b^{D-1}$，就通过[仿射判据](docs/slow-returns.zh-CN.md)。在 200 位时，这给出超过 $1.88\times10^{23}$ 条[互不相交的二进制轨道](docs/slow-graph.zh-CN.md)，其他每个这样的进制也都超过 $1.42\times10^{20}$ 条。[前七档判据](docs/slow-rings.zh-CN.md)给出的起点集合完全相同。 |
| 哪些二进制轨道按每两步增一位的速度增长，且累计误差有界？ | ★ [恰好是最终通过四步判据的轨道](docs/binary-rate.zh-CN.md)。所有无限等待在剥去外层后[最终都进入最小周期为二的循环](docs/half-cycles.zh-CN.md)。在 44 位起点中，**68,328,114,187** 个从头就永久交替增位。该位数下，连续成功 [292,133 轮](docs/half-limits.zh-CN.md)就足以断定以后永远成功。 |
| 四进制的外层数位多快能稳定？ | ★ 若增位模式永久重复 `001`，`10…00` 内侧的[第一层](docs/quad-delay.zh-CN.md) `3…0` 最迟在第 **9** 轮出现，[第二、三层](docs/quad-layers.zh-CN.md)最迟在第 **11、14** 轮出现。三个上界都能达到，最短起点分别有 32、38、48 位。[第四至第七层](docs/quad-sweeps.zh-CN.md)最迟在第 **16、18、20、22** 轮出现，同一 48 位起点同时达到这四个上界。每 22 轮至少多七层。 |
| 16 位以内的二进制起点判定了多少？ | ★ [四个代表决定余下 237 个起点](docs/binary-frontier.zh-CN.md)。在 1 到 65,535 中，39,256 个已知在正步遇到回文，26,042 个已证明从第一步起永远避开回文。 |
| 怎样用有限步证明整条轨道永不回文？ | 在任意进制下，若用[相同步数连续两次在末尾补零](docs/shift-rigidity.zh-CN.md)，进制必为二次幂，起点必为严格利克瑞尔数。若已知 $b=2^r$，只需验证经过 $r+1$ 步[恰好补一个零](docs/shift-certificate.zh-CN.md)。分类和计数均经 Lean 验证。 |
| 补零后最早何时能出现回文？ | 在进制 $b\ge3$ 下，若第一步就补零，[最早回文时刻](docs/one-shift.zh-CN.md)是第 $1+\lfloor\log_2 b\rfloor$ 步。[倍数公式](docs/shift-duration.zh-CN.md)至多再维持一步。对进制 $2^q-1$，[补零步数](docs/mersenne-shifts.zh-CN.md)只能是 1 或 $q$。从[回文起点补零](docs/pal-shift.zh-CN.md)的进制必为二次幂。 |
| 补零之前，回文能连续出现多久？ | 允许进制变化时，[九位数构造](docs/visit-chain.zh-CN.md)能实现任意正长度的连续回文。进制不超过一百万时，从非回文起点出发，[有 65 个进制能在补零前遇到回文](docs/shift-visits.zh-CN.md)。分类给出全部 69 种非空时刻组合及其可行位数。 |
| 单凭进位能反推出进制吗？ | 对任意移位 $T_b^p(x)=bx$，只要 $p\ge2$，[进位记录就能唯一确定进制和起点](docs/carry-inversion.zh-CN.md)。[全进制搜索](docs/carry-census.zh-CN.md)给出 296 个进制里的 3,523 个非回文起点。若要求移位前全程无回文，每种步数都只有[一个最短解](docs/short-shifts.zh-CN.md)，在 $2^p-1$ 进制下恰为六位。若末位非零，[七位起的所有长度](docs/nonzero-shifts.zh-CN.md)在每种步数下可用同一进制实现。 |
| 多少层进位计数能确定进制？ | ★ 在交替增位回归中，[每层四个计数](docs/rim-radix.zh-CN.md)即可。若进制数值用 $k$ 个二进制位表示，至多读[两倍位数再加两层](docs/rim-prefix.zh-CN.md)。[126 和 127 进制](docs/rim-neighbors.zh-CN.md)各有一个 28 位数，前 13 层的记录完全相同。 |
| 增位间距不等时能反推什么？ | ★ [五层进位](docs/cadence-radix.zh-CN.md)就能在 100 亿以内认出 13 进制。[两种算法](docs/cadence-spacing.zh-CN.md)还原了 248 个进制的全部 261 份记录。允许任意重复字时，只要周期固定、两端固定字的长度有界，就[只有有限多个进制](docs/cadence-limit.zh-CN.md)，中间间隔可以任意长。 |
| 进位相同的两个进制能有多近？ | ★ 若增位之间都有普通步、至少一处超过一步，且间隔列表没有更短周期，那么前 $d$ 层进位相同的两个不同进制[至少相差](docs/primitive-spacing.zh-CN.md) $3^d$。每个深度都有[取等实例](docs/spacing-construction.zh-CN.md)，四层时可取 101 和 182 进制。 |
| 只知道一半数位，能否恢复整个解？ | [三族无穷多个进制](docs/shift-languages.zh-CN.md)的定步补零解都能从任意一端的半段数位恢复。其中一族的计数由[斐波那契数和卢卡斯数](docs/shift-rank.zh-CN.md)加上周期修正给出。[互补块拼接](docs/complement-packets.zh-CN.md)能在**任意进制**下保留移位前的每个回文时刻。 |
| 三次加法能证明回文此后永不再回文吗？ | [二进制回文在第三步恰好变为自身八倍](docs/triple-pal.zh-CN.md)就可以。Lean 给出了全部解。仅 200 位就有 **20,659,429,692,245** 个这样的正步定义利克瑞尔数，轨道两两不交。 |
| 回文能连续出现多少次？ | ★ [各进制的精确上限](docs/pal-chains.zh-CN.md)，十进制 4 次，三进制 5 次，七进制 8 次。二进制[隔一步最多连续四次回文](docs/pal-spacing.zh-CN.md)，在 200 位时恰有 355,578,467,742 个起点达到上限。 |
| 哪些起点一步得到回文？ | ★ [数位判据与精确计数](docs/pal-landings.zh-CN.md)。十位十进制起点中，恰有 52,488 个一步得到十一位回文，只产生 16 个不同的结果。 |
| 不等长的两个增长字可以随意搭配吗？ | 若长字的数位不全相同，[它的最小周期与短字的长度必须有大于一的公因数](docs/coprime-overlap.zh-CN.md)。任何进制、任何步数都排除一侧单个数位、另一侧非恒定三位字的回归。 |
| 同一次相加的输出两侧能出现哪些周期？ | ★ 在任意 $b\ge3$ 的进制里，两段非常数周期字能任意延长，[当且仅当它们的最小周期有大于一的公因数](docs/strip-periods.zh-CN.md)。[证明](docs/strip-obstruction.zh-CN.md)进一步给出[任意互素周期对的精确上限](docs/strip-limits.zh-CN.md)。周期 3 与 5 在**三进制能匹配 20 对**，在**所有更大进制能匹配 28 对**。另见[奇偶性](docs/strip-parity.zh-CN.md)和[周期 2](docs/strip-two.zh-CN.md)的推导。 十进制中恰有 [14 种模式](docs/strip-shapes.zh-CN.md)达到 28 对。 |
| 两个互素周期何时能任意延伸？ | ★ 若周期都大于一，[仅限二进制](docs/binary-strips.zh-CN.md)，周期必须为 2 与 $6k+3$，两侧可以互换。两个短块即可构造全部情形，[模三证明](docs/binary-phases.zh-CN.md)排除其他组合。 [排满两个共同周期](docs/binary-ceiling.zh-CN.md)就要求一侧周期为 2。若另一个奇周期 $v$ 与 3 互素，[最大长度](docs/binary-marks.zh-CN.md)恰为 $4v$ 对。 |
| 二进制一侧交替时有多少种模式？ | ★ [全周期计数公式](docs/binary-loops.zh-CN.md)给出最小周期为 2 和 9 时的 **108 种**模式，周期 9 的[强制延伸门槛](docs/binary-finite.zh-CN.md)为 22 对。最小周期为 2 和 11 时，[4 种模式](docs/binary-patterns.zh-CN.md)达到有限上界 44 对。 |
| 一侧交替时，有多少种模式能达到上限？ | ★ 三进制的[六行构造](docs/ternary-strips.zh-CN.md)给出 2 种或 6 种模式。从四进制起，[模式数可以指数增长](docs/strip-alternating.zh-CN.md)。十进制中周期 2 与 9 有 462 种模式，可用[四个进位状态](docs/strip-states.zh-CN.md)推导。 |
| 只问前 176 步是否出现回文呢？ | 输入 1,000 位十进制数，从左到右[只读一遍](docs/guarded-comparison.zh-CN.md)的确定性精确算法在中点至少需要 **1,326 比特**。 |
| 典型输入要等多久？ | 对均匀选取的 $D$ 位十进制数，固定 $0<\varepsilon<4/3$，在 $(4/3-\varepsilon)\log_{10} D$ 步内遇到回文的概率[趋于零](docs/typical-delay.zh-CN.md)。 |
| 能用有限状态机识别利克瑞尔数吗？ | **不行**。在所有 2 的正整数次幂进制和 3、5、6、9、11、13 进制，两种定义下的完整语言都[不是正则语言](docs/lychrel-intersection.zh-CN.md)。把两个集合分别写入数的两端，就能让它是否永远避开回文恰好取决于两集合有无交集。 |
| 同样长的起点能给出多少条不同轨道？ | 在 802 进制中，从 1,000 位数出发至少能得到 **137,438,953,470** 条不相交的轨道。[返回编码](docs/return-codes.zh-CN.md)给出四个进制中判定轨道是否相遇的充要条件和相应计数。 |
| 一个数能有很多前驱，而每个前驱都没有前驱吗？ | 对每个二次幂进制 $b\ge4$，从 23 位起每增加两位，[构造中的精确祖先数](docs/power-roots.zh-CN.md)就乘以 $b$。其中一个 23 位四进制目标恰有 48 个祖先，全部是严格版利克瑞尔数。 |
| 只有一代祖先的目标也能有指数多个吗？ | [210 个进制](docs/alternating-roots.zh-CN.md)都能做到。26 进制的 1,000 位严格利克瑞尔数中，至少 $9.15\times10^{804}$ 个没有前驱，产生至少 $5.73\times10^{264}$ 个不同的一步像。从 56 位起，[Lean](formal/Alternating26.lean) 还对每个位数给出了一个目标的精确祖先数。 |
| 哪些整数能由反转相加得到？ | [所有进制的精确计数](docs/two-widths.zh-CN.md)给出 1,759,313 个十位十进制输出，其中仅 21 个有两种前驱位数。在大于 2 的每个二次幂进制中，从七位起每个位数都有[兼具两种前驱位数的严格利克瑞尔目标](docs/radix-shift.zh-CN.md)，且七位时唯一。[二进制](docs/binary-overlap.zh-CN.md)的可行位数恰好是 10 位和所有至少 12 位的情形。 |
| 同一个二进制目标最多能有多少前驱？ | 从 17 位起，每个位数都有严格利克瑞尔数达到[两种前驱位数的最优界](docs/binary-peak.zh-CN.md)。一个 1,000 位的目标有 $2^{494}$ 个长前驱和 $2^{495}$ 个短前驱。两者的乘积和较小值都已最大。 |
| 哪些起点会汇入同一个数？ | 对一类[七位目标](docs/entrance-times.zh-CN.md)，项目在任意进制中都给出了完整的前驱分类。十进制中，能到达 **1,098,900** 的起点连同目标本身共 **921** 个。从第 1 步开始检查，它们都在第 10 至 13 步之间首次出现回文。 |
| 能把回文出现的时刻原样搬到更长的数上吗？ | 在任意进制中，[用两份起点构造新数](docs/verified/appendix-lift/README.zh-CN.md)，就能在每个充分大的位数上重现指定有限步内的回文与非回文时刻。十进制 `10000` 的前 53 步，从 **31 位**起每个位数都能重现。 |
| 数位的读取顺序有多重要？ | 从第 1 步计数，判定能否达到[第十二次回文纪录](docs/verified/appendix-paired/README.zh-CN.md)时，256 位输入按自然顺序从中间切分，矩阵秩为 **120,828**。由外向内成对读取镜像数位，任意位数、任意切分位置的秩都**不超过 28**。这是算术张量几何（ATG）的一项应用。 |
| 位数增长有什么规律？ | 在 25 和 26 进制中，[所有正整数轨道](docs/dyadic-growth.zh-CN.md)的长期平均增长率下限都至少是**每 9 步增加 2 位**。在二进制中，若增位与否的序列最终呈周期性且最小周期不超过 18，就[只能交替增位](docs/binary-periodic-overflow-schedules.zh-CN.md)。 |
| 最外两对数位能预测怎样的增位速度？ | [两对数位定理](docs/dyadic-rates.zh-CN.md)给出适用于所有正整数起点的增位率下界。96 至 127 进制中，**28 个进制**长期平均至少每六步增一位，另有两个进制至少每 13 步增两位。[四类例外](docs/dyadic-cycles.zh-CN.md)在局部模型中都有显式闭路。 |
| 什么时候多看一对数位就能提高下界？ | 在[比二的幂小三的进制](docs/four-pairs.zh-CN.md)中，从 61 进制起，第四对数位能严格提高前三对所给的下界。例如在 61 进制里，每条正整数轨道长期平均至少**每 35 步增六位**。模型中[取等的间隔](docs/five-gaps.zh-CN.md)能连续出现五次，不能连续六次。 |
| 最慢增位能连续保持多久？ | 在 $b=2^L-1$ 的进制中，只有七进制可以连续保持任意多次。3、15、31 进制的[精确上限](docs/mersenne-caps.zh-CN.md)分别为 5、15、9 次，**所有** $L\ge6$ 的上限都是 8 次。若从刚增位时起算，每个有限上限都少一次。 |
| 两头都一样，能判断中途有无回文吗？ | 在 $b=2^L-1$、 $L\ge5$ 时，任意 $D\ge71$ 都能[只改中央一位](docs/scale-digits.zh-CN.md)，让两条轨道在 $8L+1$ 步内前后各 $\lfloor(D-17)/2\rfloor$ 位始终相同，却只有一条在 $2L$ 步时成为回文。[固定七十位](docs/isolated-centers.zh-CN.md)还能让中央任意填充都连续八次取等。 |
| 一种成功的构造能覆盖多少进制？ | 固定周期，每次返回时两端恢复原状，中间一段相同数字增长一位。随着进制上限提高，[允许这种构造的进制比例](docs/one-overflow-density.zh-CN.md)趋于**零**。其他构造仍有可能。 |
| 重复进位环能产生新的进制吗？ | [十五位目录](docs/complete-carry-pumping-catalogue.zh-CN.md)中的 **245,322 个模板**已全部分类。在每个模板的指定位置重复同一个环，无论重复多少次，都无法得到另一个可用的进制。 |

[衍生研究导读](docs/related-research.zh-CN.md)给出了具体例子、证明入口和适用范围，还解释了为什么固定两端的单段增长模型在[十进制中至少需要 52 步、六进制中至少需要 56 步](docs/verified/appendix-frontier/README.zh-CN.md)才能返回，以及辅助进位映射的研究能排除哪些模式。

## 如何复现？

在仓库根目录使用 Python 3.11 或更高版本，依次验证三进制构造、输出选定的三进制起点、检查原目录中的全部 231 个见证和新增批次。

```sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/ordinary_catalog.py --base 3
python3 -B scripts/ordinary_catalog.py
python3 -B -I scripts/return_seeds.py
python3 -B -I scripts/single_census.py
python3 -B -I scripts/return_nine.py
python3 -B -I scripts/quinary.py
python3 -B -I scripts/quinary_short.py
python3 -B -I scripts/quinary_earlier.py
python3 -B -I scripts/quinary_span.py
python3 -B -I scripts/quinary_basin.py --small --audit
python3 -B -I scripts/quinary_fibers.py
python3 -B -I scripts/quinary_entrance.py
python3 -B -I scripts/quinary_palindromes.py
python3 -B -I scripts/quinary_codes.py --count 3000
python3 -B -I scripts/quinary_sets.py
python3 -B -I scripts/paired_seeds.py
```

用 [xmake](xmake.lua)、GCC、OpenMP 和 GMP 构建 [C++20 搜索程序](docs/native-search.zh-CN.md)。Python 负责调度实验和独立核验算术。以下命令复现扫描器测试。

```sh
xmake -j4
xmake test
python3 -B scripts/replay_ordinary.py --bin-dir build/native --groups scan
```

[验证指南](docs/verified/README.zh-CN.md)列出了经 Lean 和 Nanoda 核验的 **562 项具名结果**、原目录中 209 个具体起点的定理，以及形式化证明之外的计算。新增证明和复现命令见[成果与证明](docs/results.zh-CN.md)。

## 引用与研究范围

**Tab Ye.** *LychrelF — Find Lychrel Number*. 初步研究，2026 年 12 月。[已归档的证明版本](https://archive.softwareheritage.org/swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/) · [归档记录](docs/submission-status.md) · [许可证](LICENSE)

OpenAI Codex 协助了数学研究、软件开发、形式化证明、验证与写作。成果尚未经同行评审。
