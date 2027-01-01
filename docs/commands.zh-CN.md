# 复现实验的命令

[English](commands.md) · **简体中文**

[项目首页](../README.zh-CN.md) · [研究导航](README.zh-CN.md) · [验证指南](verified/README.zh-CN.md)

在仓库根目录运行示例。构建依赖和扫描器选项见[原生搜索指南](native-search.zh-CN.md)。下列命令分属不同实验和历史记录，可以按需选用。部分命令会写入 `results/`，若要保留存档结果，请在副本中运行。

## 核对新增成果

在仓库根目录执行下列命令，检查保存的起点、搜索覆盖范围、编码实例和小型十进制证书。

```sh
xmake -j4
xmake test
python3 -B -I scripts/return_seeds.py
python3 -B -I scripts/single_census.py
python3 -B -I scripts/return_nine.py
python3 -B -I scripts/return_minima.py
python3 -B -I scripts/return_ranges.py
python3 -B -I scripts/return_codes.py
python3 -B -I scripts/intersection.py
python3 -B -I scripts/decimal_bounds.py
python3 -B -I scripts/quinary.py
python3 -B -I scripts/quinary_short.py
python3 -B -I scripts/quinary_fibers.py
python3 -B -I scripts/root_blocks.py
python3 -B -I scripts/power_roots.py
python3 -B -I scripts/quinary_entrance.py
python3 -B -I scripts/quinary_codes.py --count 3000
python3 -B -I scripts/quinary_search.py --count 3000
python3 -B -I scripts/quinary_palindromes.py
python3 -B -I scripts/quinary_sets.py
python3 -B -I scripts/seven.py
python3 -B -I scripts/middle.py
```

[原生计算指南](native-search.zh-CN.md)列出了各项完整复算。要重建进位图、重新核验 Lean 证明或检查十进制大证书，
分别参阅[返回最小值](return-minima.zh-CN.md)、[返回编码](return-codes.zh-CN.md)、[集合相交](lychrel-intersection.zh-CN.md)和[十进制界](decimal-window.zh-CN.md)。
下文早期命令的按需编译选项仅适用于早期程序。

### 复核十进制成果

编译所需的两个 C++ 程序后，先查询指定最外七对和的例子，再检查随机等待时间的代价向量和两段 7436 的前像数。以下命令不会改写 `results/`。

```sh
xmake -b decimal_seven_pairs
xmake -b decimal_pell
python3 -I -B scripts/decimal_seven_pairs.py --lookup F5926II
python3 -I -B scripts/decimal_separated.py --lookup F5926II 61
python3 -I -B scripts/decimal_samples.py
python3 -I -B scripts/decimal_pell.py
```

下面两条命令只用 CPU 即可核对两个检查点的摘要及其共同端点。要重做长程加法并逐项核验进位，请使用下表所链接的完整流程。

```sh
python3 -I -B scripts/decimal_bridge.py
python3 -I -B scripts/decimal_checkpoint.py
```

如需重新搜索或用两个检查器复核 Lean 证明，请使用相应证明笔记中的命令。各项复算的耗时和存储需求差别很大。

| 结论 | 复现说明 |
|---|---|
| 196 的前两亿步 | [前一亿步](decimal-100m.zh-CN.md) · [后一亿步](decimal-checkpoint.zh-CN.md) · [第 6,200 万步的衔接](decimal-bridge.zh-CN.md) |
| 首次回文时间 | [七对数位和](decimal-seven-pairs.zh-CN.md) · [更大位数](decimal-separated.zh-CN.md) · [196 的补零门槛](decimal-padded.zh-CN.md) · [随机起点](decimal-samples.zh-CN.md) |
| 与指定轨道汇合 | [三次加法](decimal-pell.zh-CN.md) · [九次加法](decimal-nine.zh-CN.md) · [任意长度的中段](decimal-nine-open.zh-CN.md) |
| 根及其比例 | [中段判据](decimal-obstruction.zh-CN.md) · [检查点计数](decimal-middle-roots.zh-CN.md) · [斐波那契界](decimal-proportion.zh-CN.md) · [三次矩估计](decimal-moment.zh-CN.md) · [门槛](decimal-threshold.zh-CN.md) |

### 分别复现搜索和证明

[五进制证明](quinary.zh-CN.md)有一段只用整数运算的短程序。下列命令把重新搜索和双内核复验分开。
限制分支数的反向搜索可能漏解。每个返回的起点都直接复核，无须假设搜索完备。

```sh
python3 -B -I scripts/quinary_short.py --search
python3 -B -I scripts/quinary_short.py --lean
python3 -B -I scripts/quinary_fibers.py --lean
python3 -B -I scripts/root_blocks.py --lean
python3 -B -I scripts/power_roots.py --lean
python3 -B -I scripts/quinary_codes.py --lean
python3 -B -I scripts/quinary_palindromes.py --search
python3 -B -I scripts/quinary_palindromes.py --lean
python3 -B -I scripts/quinary_sets.py --lean
```

下列命令复核[六步分类](six-returns.zh-CN.md)的覆盖范围、正例以及 [197 进制三位块](triple-197.zh-CN.md)。完整原生搜索的命令与内存需求见分类页。

```sh
python3 -B -I scripts/six_returns.py
python3 -B -I scripts/six_examples.py --lean
python3 -B -I scripts/triple197.py --lean
python3 -B -I scripts/triple_paths.py
```

[四步普查](four-survey.zh-CN.md)列出了编译命令。先核验数位，再按需复验全部 [127 个数位打包证明](packed-digits.zh-CN.md)。

```sh
python3 -B -I scripts/four_survey.py
python3 -B -I scripts/four_survey.py --lean
```

[四步普查续表](four-extension.zh-CN.md)覆盖到 500001 进制，共有 130 个实例。第二条命令仅凭进位总数还原其中增长两位的 123 个进制。

```sh
python3 -B -I scripts/four_survey.py --extension
python3 -B -I scripts/rim_radix.py --extension
python3 -B -I scripts/four_survey.py --extension --lean --workers 1
```

复核[六步或八步的八个起点](short-cycles.zh-CN.md)时，先检查数位文件。
最后一条命令重建搜索路径并检查证明。

```sh
python3 -B -I scripts/short_cycles.py
xmake build paired_short
python3 -B -I scripts/short_cycles.py --search --lean
```

[其他成对增长进制](paired-short.zh-CN.md)可用 `python3 -B -I scripts/paired_seeds.py` 复核已保存的数码。
下面的完整证明可能需要数小时，分别保存在不同目录中。最大的例子见[分块证明](results.zh-CN.md#4073906-进制的长证明)。

```sh
python3 -B -I scripts/paired_seeds.py --lean --keep build/paired-lean
python3 -B -I scripts/block_seed.py --keep build/block-lean
```

用下列命令核查[首尾反复重现](end-recurrence.zh-CN.md)与[七进制阈值](seven-matches.zh-CN.md)。原生程序构建与完整搜索命令见 [42 步内的排除](seven-returns.zh-CN.md)。

```sh
python3 -B -I scripts/return_frames.py --lean
python3 -B -I scripts/seven_record.py --lean
python3 -B -I scripts/seven_exterior.py
python3 -B -I scripts/seven_gaps.py
```

[28 对判据](decimal-palindrome.zh-CN.md)给出相位标记和中央枚举的命令。[可行位数分类](decimal-spacing.zh-CN.md)给出 67 个补位实例、无限族、计数和 Lean 复验的命令。

十进制前 47 步的完整搜索及 34 步实例的独立复验，见 [21145 对的精确阈值](decimal-depth.zh-CN.md)。

[十进制两端吻合](decimal-ends.zh-CN.md)、[全九数](maximal-repdigits.zh-CN.md)及 [176 步比较](guarded-comparison.zh-CN.md)的复现命令各见相应证明。前两项需要较大规模的有限计算。

[九个进制的增长界](root-images.zh-CN.md)需要分别核对起点数和第一次输出数的整数证书。对[二次幂进制中的单个目标](power-roots.zh-CN.md)，最后一条命令按从零开始的编号选择前驱。

```sh
python3 -B -I scripts/verify_paired_preimages.py --bin-dir build/native
python3 -B -I scripts/root_images.py --bin-dir build/native
python3 -B -I scripts/power_roots.py --base 4 --digits 23 --index 0
```

### 运行历史核验

历史完整性测试会比对当时的源码校验值，包括旧文档和旧构建文件。运行原版完整 Python 测试时，请用[与证书对应的源码版本](submission-status.md#historical-packages)。
当前的算术和文档回归测试可用以下命令。

```sh
python3 -B -m unittest discover -s tests -p test_quinary.py
python3 -B -m unittest discover -s tests -p test_roots.py
python3 -B -m unittest discover -s tests -p test_word_growth.py
python3 -B -m unittest discover -s tests -p test_new_returns.py
python3 -B -m unittest discover -s tests -p test_lychrel_intersection.py
python3 -B -m unittest discover -s tests -p test_decimal_bounds.py
python3 -B -m unittest discover -s tests -p test_decimal_growth.py
python3 -B -m unittest discover -s tests -p test_public_docs.py
```

## 从仓库根目录运行

使用 Python 3.11 或更高版本，参考库只依赖标准库。主要搜索使用 [C++20、GMP 与 OpenMP](native-search.zh-CN.md)。以下命令默认按需编译原生程序。要复用 `xmake -j4` 的构建结果，可为相应的原生子命令加上 `--bin-dir build/native`。即使选择了其他进制，起点参数也始终按十进制输入。

```bash
# 追踪精确数位与进位链。
python3 -m lychrelf trace 196 --base 10 --steps 10

# 发现仿射重复段，并对全部参数验证。
python3 -B scripts/native_scan.py patterns 318 --base 4 --steps 120

# 搜索重复块，用精确根界排除回文。
python3 -B scripts/native_scan.py block-patterns 22 --base 2 --steps 200 --max-block-width 4

# 为指定的 2 的幂进制生成已有证明的构造。
python3 -m lychrelf power-family --base 8

# 恢复并核验 2、4、11、17、26 进制的已知实例。
python3 -B scripts/native_scan.py examples --output build/known_examples.json

# 重新核验保存的起点，按最终进入的仿射族分类。
python3 -m lychrelf classify results/multibase_1_1024_steps300.json \
  --output results/family_catalogue_1_1024.json

# 并行搜索多个进制，区间不包含 --stop。
python3 -B scripts/native_scan.py study --bases 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 \
  --start 1 --stop 1025 --steps 300 --pattern-steps 300 --workers 2 \
  --output build/multibase_1_1024_steps300.json

# 对保存的未决起点再做重复块搜索。
python3 -B scripts/native_scan.py followup --all-survivors \
  --output build/block_followup_all.json

# 有限复核已独立证明的进位判据。
python3 scripts/check_carry_criteria.py

# 比较同一结构模板在 2 到 36 以及 64、128、256 进制中的表现。
python3 scripts/probe_template.py

# 直接枚举增长外壳内的短核心，精确核对转移。
python3 scripts/explore_shells.py

# 检查二进制有限核心判据，验证每个被接受的构造。
python3 scripts/check_binary_cores.py

# 求解迁移已有构造时所需的列方程。
python3 scripts/analyze_carry_skeletons.py

# 将兼容的外壳与核心精确递推对照。
python3 scripts/search_shell_core_map.py

# 对 2 至 36 进制的任意长度分类外围方程。
python3 scripts/outer_carry_automaton.py

# 使用通用进制算术判据，检查一个无穷外壳族。
python3 scripts/probe_outer_bases.py --max-base 20000 \
  --output results/outer_base_arithmetic_bases2_20000.json

# 判定指定的四步核心返回，不限制宽度。
python3 scripts/core_return_automaton.py
python3 scripts/base26_core_loops.py
python3 scripts/base26_complete_core_language.py
python3 scripts/probe_core_base_arithmetic.py
python3 scripts/certify_extended_base_shells.py
python3 scripts/parametric_core_bases.py --max-width 11
python3 scripts/certify_base1286_shell.py
python3 scripts/certify_universal_core_lifts.py
python3 scripts/certify_run_core_lifts.py
python3 scripts/validate_run_core_lifts.py
python3 scripts/classify_shared_core_languages.py
python3 scripts/validate_shared_core_languages.py
python3 scripts/certify_shared_core_grammar.py
python3 scripts/validate_shared_core_grammar.py
python3 scripts/certify_universal_core_insertions.py
python3 scripts/validate_universal_core_insertions.py
python3 scripts/certify_core_wrappers.py
python3 scripts/validate_core_wrappers.py
python3 scripts/certify_shared_core_codec.py
python3 scripts/validate_shared_core_codec.py
python3 scripts/audit_unary_core_closure.py
python3 scripts/certify_core_constructor_obstructions.py
python3 scripts/validate_core_constructor_obstructions.py
python3 scripts/certify_core_contexts.py
python3 scripts/validate_core_contexts.py
python3 scripts/certify_base146_context_shells.py
python3 scripts/validate_base146_context_shells.py
python3 scripts/certify_base146_core_codec.py
python3 scripts/validate_base146_core_codec.py
python3 scripts/certify_core_base_bounds.py
python3 scripts/validate_core_base_bounds.py
python3 scripts/certify_binary_single_extra_overflow.py
python3 scripts/review_binary_single_extra_overflow.py
python3 scripts/core_lift_normal_form.py
python3 scripts/classify_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_bases.py
python3 scripts/check_base1286_tail_separation.py
python3 scripts/probe_core_carry_pumping.py
python3 scripts/validate_core_carry_pumping.py
python3 scripts/check_outer_quadratic_obstructions.py
python3 scripts/search_core_return_bases.py --min-base 2 --max-base 2000 --state-cap 100000
python3 scripts/validate_extended_core_search.py
python3 scripts/certify_discovered_shell_families.py
python3 scripts/scan_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_positive_search.py
python3 scripts/probe_palindromic_forest_invariants.py
python3 scripts/probe_modular_carry_centering.py
python3 scripts/probe_short_absorption_cores.py
python3 scripts/validate_short_absorption_cores.py
python3 scripts/probe_one_digit_plateaus.py
python3 scripts/validate_one_digit_plateaus.py
python3 scripts/probe_reachable_plateau_carries.py
python3 scripts/validate_reachable_plateau_carries.py
python3 scripts/probe_raw_plateau_carry_depth.py
python3 scripts/validate_raw_plateau_carry_depth.py
python3 scripts/review_raw_plateau_images.py
python3 scripts/probe_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_completion.py
python3 scripts/review_raw_plateau_completions.py
python3 scripts/certify_periodic_local_obstructions.py
python3 scripts/validate_periodic_local_obstructions.py
python3 scripts/certify_binary_minimum_growth.py
python3 scripts/validate_binary_minimum_growth.py
python3 scripts/certify_binary_temporal_boundaries.py
python3 scripts/validate_binary_temporal_boundaries.py
python3 scripts/certify_binary_overflow_schedules.py
python3 scripts/validate_binary_overflow_schedules.py
python3 scripts/certify_binary_two_copy_boundaries.py
python3 scripts/validate_binary_two_copy_boundaries.py

# 穷举八步返回图并对比完整语言。
python3 scripts/long_core_return_automaton.py --radius 2 --max-seconds 180 \
  --max-states 200000 --output results/long_core_return_automata_radius2.json
python3 scripts/validate_long_core_returns.py
python3 scripts/probe_core_period_congruences.py
python3 scripts/validate_core_endpoint_dynamics.py
python3 scripts/search_normalized_core_termination.py
python3 scripts/validate_normalized_core_termination.py
python3 scripts/endpoint_pruned_core_returns.py --radius 3 \
  --output results/endpoint_pruned_radius3_reduced_graphs.json.gz
python3 scripts/validate_endpoint_pruned_graphs.py
python3 scripts/image_filtered_core_returns.py --bases 14 20 24 36 \
  --radius 4 --max-states 10000 --max-seconds 10 \
  --output results/image_filtered_radius4_graphs.json.gz
python3 scripts/validate_core_image_language.py
python3 scripts/validate_core_exact_image.py
python3 scripts/exact_image_filtered_core_returns.py --bases 14 20 24 36 \
  --radius 5 --max-states 10000 --max-seconds 10 \
  --max-short-candidates 1000000 --max-short-seconds 10 \
  --output results/exact_image_filtered_radius5_graphs.json.gz
python3 scripts/validate_exact_image_core_graphs.py

# 推导单段增长边界与任意次数多项式的反转。
python3 scripts/analyze_one_run_boundaries.py
python3 scripts/probe_one_run_periods.py
python3 scripts/validate_one_run_periods.py
python3 scripts/close_one_run_period_twelve.py
python3 scripts/validate_one_run_period_twelve.py
python3 scripts/certify_exterior_growth_bounds.py
python3 scripts/validate_exterior_growth_bounds.py
python3 scripts/classify_exterior_equality.py
python3 scripts/validate_exterior_equality.py
python3 scripts/certify_exterior_block_twenty.py
python3 scripts/validate_exterior_block_twenty.py
python3 scripts/review_exterior_block_twenty.py
python3 scripts/certify_exterior_block_twenty_four.py
python3 scripts/validate_exterior_block_twenty_four.py
python3 scripts/probe_multifront_polynomials.py
python3 scripts/classify_polynomial_results.py
python3 scripts/followup_multifront_polynomials.py
python3 scripts/probe_periodic_polynomials.py
python3 scripts/validate_periodic_polynomials.py
python3 scripts/review_periodic_supported_denominators.py
python3 scripts/analyze_periodic_bulk.py
python3 scripts/probe_three_digit_interiors.py
python3 scripts/validate_periodic_bulk.py
python3 scripts/review_periodic_bulk.py

# 固定 26 进制的阶段布局，改变所有内部进位。
python3 scripts/search_layout_carries.py
python3 scripts/classify_carry_results.py

# 从起始二次多项式直接恢复已知循环。
python3 scripts/recover_coefficient_controls.py

python3 -m unittest discover -s tests -v
```

命令输出 JSON，用 `--output` 可以写入文件。精确算术模块内部按最低位在前的顺序存储数位，显示的数字、重复块和模板签名按最高位在前排列。

仿射模式检测器默认用三个周期拟合，再用至少三个周期核验。默认搜索上限为周期 12、进入步数 64。这些上限约束发现候选的过程，成功的符号证书仍然覆盖其声明的全部参数。重复块检测器使用对齐的分块和固定边界，没有穷尽所有可能的分解。

## 如何理解结果状态

| 状态 | 含义 |
|---|---|
| `palindrome_found` | 精确计算已到达回文。 |
| `unresolved_within_limit` | 在给定的有限步数内未发现回文，结论仍未确定。 |
| `empirical_pattern` / `empirical_block_pattern` | 有限样本符合一个候选族。 |
| `verified_symbolic_family` / `verified_symbolic_block_family` | 已证明对每个非负参数都满足精确恒等式和非回文条件。还须证明具体起点能进入该族。 |
| `verified_symbolic_orbit` | 通用转移恒等式和参数正向增长的递推证明了起始模板的所有成员，包含进入重复阶段前的符号路径。 |
| `verified_binary_core` | 有限核心满足已列出的定理，其四阶段外壳族对所有 $k\ge2$ 成立。 |
| `verified_coefficient_family` | 精确的二次多项式反转、正比例闭合和非回文界共同证明了一个明确的公共参数域上的构造。 |
| `verified_polynomial_family` | 在支持的任意多项式次数下，所有系数及符号前缀均满足相同的证明要求。 |
| `verified_one_run_boundary_family` | 已用标准数位的精确边界递推、正增长和非回文性证明了公共参数域上的单段增长族。 |
| `verified_constant_drift_obstruction` | 一个符号不变区域排除了将来任何有限步的缩放多项式返回，起点的利克瑞尔性质仍待判断。 |
| `finite_columns_feasible` | 已有进位分配能满足采样布局，仍须核验覆盖全部参数的证书。 |
| `no_assignment_for_sampled_layout` | 完备的精确搜索排除了指定的有限列方程组，因此相应的全参数布局也不可行。 |
| `node_limit_reached` | 在节点预算内无法确定进位分配是否可行。 |
| `proved_by_symbolic_family` / `proved_by_symbolic_block_family` | 无穷族与指定起点进入该族的完整路径均已核验。 |
| `finite_checks_passed` | 有限回归检查通过，单凭此状态不能得出关于无穷轨道的证明。 |
| `not_verified` / `rejected_seed_prefix` | 某项证明条件未通过，不能据此推断将来一定出现回文。 |

这些程序使用显式代数和精确的整数、有理数运算。程序本身未经形式化内核验证。已有公开构造的重新发现不计作新成果。
