# C++ 搜索与独立复算

[English](native-search.md) · **简体中文**

[项目首页](../README.zh-CN.md) · [研究导航](README.zh-CN.md) · [命令参考](commands.zh-CN.md)

## 一次构建，多次调用

批量轨道计算、模式搜索、图遍历、大整数计数和数值线性代数由 C++20 完成。Python 负责调度任务并核验结果。原有 Python 模块可用于对照和复现早期实验。历史探索脚本中还保留了一些独立的 Python 搜索。

准备 Python 3.11 或更高版本、支持 OpenMP 的 GCC、GMP 的 C++ 开发头文件与库，以及 [xmake](https://xmake.io/) 3.0 或更高版本。[构建配置](../xmake.lua)直接使用系统库。参考环境是 64 位 Linux，单个数位可存入 `unsigned long`。Python 只需标准库。在仓库根目录执行下列命令。

~~~sh
xmake f -m release
xmake -j4
xmake test
python3 -B scripts/replay_ordinary.py --bin-dir build/native
~~~

默认的 release 构建将 63 个程序和三个 C++ 测试放到 `build/native`。只需扫描器时，可运行 `xmake build native_scan`。想用其他输出目录时，可执行 `xmake f -o build/other` 后重新构建，给 Python 传入 `--bin-dir build/other/native`。

另有可选的 `wide_cuts` 目标，需要支持无符号 `_BitInt` 扩展的 Clang。它为最大的单段增长搜索编译两个额外位宽的版本，运行时不用 OpenMP。默认复算不需要这两个程序。

在原有 `replay_ordinary.py` 对应的命令中，省略 `--bin-dir` 时，Python 按需调用 g++，在临时目录单独编译相应程序。显式指定目录时，所需的可执行文件应已位于该目录。修改 C++ 源文件或头文件后，请再运行一次 `xmake`。

如果把源码包解压到另一个 xmake 项目内部，请在解压目录运行 `xmake f -P . -m release`、`xmake -P . -j4` 和 `xmake test -P .`，以确保构建的是刚解压的代码。打包脚本在复算时会自动指定当前目录。

## 新增搜索与验证

下列程序使用 xmake 构建的可执行文件，默认位于 `build/native`。在[命令参考](commands.zh-CN.md)中可以先试不重新搜索的检查。
完整复算时单独运行各行，尤其是内存占用较大的图搜索和十进制证书重建。

| 主题 | C++ 程序 | 核验内容 |
|---|---|---|
| [最小进制与普查](return-minima.zh-CN.md) | `return_search`，`return_orbits` | 两套进位方程求解法，所有延期个例均须补算。Python 重算进制和中央数码覆盖量，逐步核查整数等式。 |
| [返回编码](return-codes.zh-CN.md) | `return_codes` | 重建全部有效状态并提取回路。Python 另用逐列进位检查相遇条件。 |
| [十进制界](decimal-window.zh-CN.md) | `decimal_window`，`decimal_density`，`reduce_decimal_density`，`audit_decimal_window` | 最后一个程序对前缀直接做整数运算，独立复查全部局部不等式。 |
| [五进制](quinary.zh-CN.md) | `quinary_search`、`quinary_entrance`、`quinary_palindromes` | 枚举外围路径，逆推更早的中心，寻找回文前驱。Python 向前相加并核验回文计数所用的每条边。 |
| [成对增长](paired-short.zh-CN.md) | `paired_short`、`audit_paired_short`、`neutral_sieve`、`audit_neutral_sieve` | 比对两套枚举，核查完整数码，再[估计密度](neutral-sieve.zh-CN.md)。 |
| [多段增长](word-returns.zh-CN.md) | `word_returns`、`word_exterior`、`alternating_strips`、`temporal_center` | 核验[最短周期](word-exterior.zh-CN.md)、[交替增长](alternating-strips.zh-CN.md)及[溢出与进位组合](neutral-windows.zh-CN.md)。 |
| [十进制两端吻合](decimal-ends.zh-CN.md) | `decimal_ends`、`audit_decimal_ends`、`decimal_ring`、`audit_decimal_ring`、`decimal_layers` | 检查 435 对的精确阈值，包括单独检查的周期 32 交替情形和 434 对反例。 |
| [十进制全九数](maximal-repdigits.zh-CN.md) | `nines` | 在每个需要有限检查的位宽，逐字节对照 C++ 输出和 Python 的压缩十进制计算结果。 |
| [七进制常数中段](seven-window.zh-CN.md) | `seven_layers` | 核查位数界所用的进位转移。 |

```sh
python3 -B -I scripts/return_seeds.py --search
python3 -B -I scripts/return_minima.py --scan
python3 -B -I scripts/return_ranges.py --scan
python3 -B -I scripts/single_census.py --scan
python3 -B -I scripts/return_nine.py --scan
python3 -B -I scripts/return_codes.py --scan --jobs 1
python3 -B -I scripts/decimal_bounds.py --density
```

加 `--lean` 可对三个起点批次及[集合相交构造](lychrel-intersection.zh-CN.md)重建 Lean 证明并交给两个内核复验。
返回编码使用单独的 `return_proofs.py`。`decimal_bounds.py --density` 复查保存的证书，更大的 `--rebuild` 和 `--window` 分别重建频率与区间下界的证书。
这些都不属于原有的默认复算组。

## 运行搜索

~~~sh
python3 -B scripts/native_scan.py scan --bin-dir build/native \
  --base 10 --start 1 --stop 1000 --steps 200 --workers 2 --output build/decimal.json
python3 -B scripts/native_scan.py study --bin-dir build/native \
  --bases 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 --start 1 --stop 1025 \
  --steps 300 --pattern-steps 300 --workers 2 --output build/study.json
python3 -B scripts/native_scan.py patterns 318 --bin-dir build/native --base 4 --steps 120
python3 -B scripts/native_scan.py patterns 255 --bin-dir build/native --base 4 --steps 90 --from-step 1
python3 -B scripts/native_scan.py block-patterns 22 --bin-dir build/native \
  --base 2 --steps 200 --max-block-width 4
python3 -B scripts/native_scan.py examples --bin-dir build/native --output build/examples.json
python3 -B scripts/native_scan.py followup --bin-dir build/native \
  --input build/study.json --all-survivors --output build/blocks.json
~~~

所有起点参数都用十进制书写。搜索区间包含 `--start`，不含 `--stop`。GMP 支持超出机器字长的起点。任务边界受机器字长限制，进制上界由平台的 `unsigned long` 决定。特别长的十进制字符串还可能触及 Python 的转换长度限制。

默认从第 0 步检查。对 `patterns`、`block-patterns`、`scan` 和 `study`，加上 `--from-step 1` 可采用 [VanLandingham 的约定](positive-steps.zh-CN.md)。后续的 `followup` 继承该设置。步数上限和首次回文时间均为绝对步数。从第 1 步检查时，拟合从第一次相加的结果开始，将相对时间和起始偏移分开报告。模式识别只检查指定长度的前缀。

[扫描器](../scripts/native_scan.cpp)分批展开起点，用 OpenMP 并行处理不同起点，按输入顺序输出结果。它负责数位加法、回文检测、连续相同数位及重复块的分解和仿射拟合。[Python 调度程序](../scripts/native_scan.py)检查输入输出格式，把每个候选交给[精确验证器](../lychrelf/proofs.py)，并核实起点进入该族的有限路径。证明一个族需要验证多项式恒等式，并排除所有未来回文。有限搜索未找到这样的族时，起点仍属未决。可用 `python3 -m lychrelf` 运行参考实现进行对照。

[独立对照](../results/native_scan_replay.json)将 313 项任务与 Python 参考结果比较，其中最大进制为 $2^{64}-1$。四份原始 JSON 报告可以逐字节重现。上面的多进制实验含 15,360 组起点和进制，其中 14,826 组出现回文，375 组有符号证书，159 组未决。后续报告会保存输入路径，逐字节比较时须沿用原始的相对路径。

上述双工作线程实验在同一台机器上的三次耗时，Python 参考实现为 1.750、1.789、1.721 秒，预编译的 C++ 程序加上 Python 核验和输出为 0.260、0.285、0.270 秒。两组中位数之比约为 6.48。计时不含编译，负载随运行变化。

## 到达七位目标的路径

~~~sh
printf '2 1048576 3\n' | build/native/short_ancestors
printf '10 0\n7 1\n10 2 27972\n' | build/native/five_chains
printf '31\n' | build/native/six_cuts
~~~

[反向搜索](six-ancestors.zh-CN.md#逆向搜索)接受闭区间，上限为 $2^{60}$，有四种模式。0 输出短表与合计，1 输出全部行，2 在全部行中加入[正步数时间](entrance-times.zh-CN.md)，3 输出时间纪录和直方图。[GMP 程序](five-chains.zh-CN.md)用整数坐标处理任意精度的进制。其模式 2 返回到达目标的准确步数，不属于该集合则返回 $-1$。负结果不能判断利克瑞尔性质。[秩计算程序](six-cuts.zh-CN.md)按包含下标 0 的三个行下标的字典序枚举十种均衡切分。它接受 2 至 80 进制，显式构造非零项，内存开销会迅速增长。

运行 `python3 -B scripts/verify_inverse_interval.py --bin-dir build/native --workers 4` 可进行[全区间对比](ancestor-counts.zh-CN.md#聚合惯例变更)。C++ 程序按每批 2,048 个进制产生结果。Python 逐行比较，按数位拆分数加权，并为每个进制检查独立公式。下表中的 `power` 默认用两个工作进程执行这项对比。

## 分组复算

[复算脚本](../scripts/replay_ordinary.py)将新结果和已保存的报告比较，不覆盖报告。只需部分实验时，可以追加 `--groups catalog scan coded temporal`。默认运行下表前九组，最后两组另需证明工具。

| 组名 | 计算和核验内容 |
|---|---|
| `catalog` | [209 个进制的目录](../results/ordinary_catalog.json)、插值、精确多项式恒等式和起点进入路径 |
| `scan` | 起点与模式对照、[两种时间约定与最大数字重复串](positive-steps.zh-CN.md) |
| `coded` | [三进制](ternary-lychrel.zh-CN.md)和[六进制](base6-orbits.zh-CN.md)的算术，包括直接插入数位块 |
| `pairs` | [外围图与中心图](paired-periods.zh-CN.md)、独立的未取商图枚举及[原像计数](paired-preimages.zh-CN.md) |
| `temporal` | 根据图和数位规则核验[全部绕行次数的排除](temporal-center.zh-CN.md)及[无界进制数列](alternating-groups.zh-CN.md) |
| `growth` | 用分块加法、整数势函数和紧循环验证[循环均值](growth-means.zh-CN.md) |
| `ancestry` | 两套原生求解器、穷举对照及正向复算验证[反向树](ordinary-ancestry.zh-CN.md) |
| `walks` | [不相交轨道编码](paired-orbits.zh-CN.md)、[切分秩](orbit-tensor.zh-CN.md)与[熵](orbit-entropy.zh-CN.md) |
| `power` | [中性原像](power-of-two-preimages.zh-CN.md)、[秩公式](atg-carry-cuts.zh-CN.md)、[加权熵](atg-entropy.zh-CN.md)、[偶数进制](even-entrance.zh-CN.md)、[五位秩](entrance-tensor.zh-CN.md)、[反向搜索](six-ancestors.zh-CN.md)、[到达与回文时间](entrance-times.zh-CN.md)、[GMP 查询](five-chains.zh-CN.md)和[六位秩](six-cuts.zh-CN.md) |
| `lean` | 较早的导出文件、[179 项联合证明](formal-suite.zh-CN.md)、重放和反例对照 |
| `catalogue_lean` | 分 12 批重新生成并核验 [209 个定理](catalogue-lean.zh-CN.md) |

~~~sh
python3 -B scripts/replay_ordinary.py --groups lean
python3 -B scripts/replay_ordinary.py --groups catalogue_lean
~~~

通过 elan 安装 `leanprover/lean4:v4.35.0`，另需 `leanchecker`、`leanexport`、`nanoda_bin`。不使用 Mathlib。[证明包记录](submission-status.md)详述源码与导出文件的核验。为控制内存，目录默认每次检查一批。内存充足时可加 `--workers 3` 并发检查，本地一次三进程重建约七分钟。图和普查各有独立验证器。数值熵估计仅用于诊断。

## 默认复算之外的大型计算

重算[单段增长边界](one-run-frontiers.zh-CN.md)还需编译可选的宽位版本。下面两条 Python 命令分别写入主报告与独立报告。为了保留已有记录，可在单独的工作副本中运行。

~~~sh
xmake build -j2 wide_cuts
python3 -B scripts/certify_one_run_frontiers.py --threads 3 --bin-dir build/native
python3 -B scripts/verify_one_run_frontiers.py --threads 3 --bin-dir build/native
~~~

完整的 131 个案例覆盖 64,830,438 种循环安排和数十亿个展开项。请预留数 GiB 内存和充足的 CPU 时间。[十亿进制普查](lifted-one-overflow.zh-CN.md)和[周期七的最小值](period-seven.zh-CN.md)各有复现说明。耗尽资源不能作出结论。成对增长周期计算的完整 Python 参考实现见 [verify_paired_python.py](../scripts/verify_paired_python.py)。

`python3 -B scripts/check_one_run_checkpoint.py --run-tests` 会写入带计时的测试记录，保留原哈希时可在副本中执行。不带选项核验历史清单需要[对应的原始版本](submission-status.md#historical-packages)。在当前目录只读运行一部分测试可用 `python3 -B -m unittest tests.test_native_scan tests.test_local_replay`。解压后的源码包请使用包内的 `SHA256SUMS` 和 `LOCAL-REPLAY.md`。
