# 固定外层数位串的归一化核心搜索

[English](normalized-shell-search.md) · **简体中文** · [专题索引](topics.zh-CN.md)

[26 进制 核心分析](base26-core-analysis.zh-CN.md) 基于显式的外层恒等式，导出一个针对 `A_k(W) = U (b-1)^k W 0^k V` 的两步映射。本笔记记录了使用该映射进行的搜索，包括在具有兼容外层数位串的进制中未能成功的结果。核心算术、非回文性以及与已知轨道的相等性被作为独立的断言保留。

后续的 [核心-返回自动机](core-return-automaton.zh-CN.md) 移除了特定两图返回到 `(b-1)W0` 时的宽度限制。在进制 2 至 36 中，它仅接受进制 2、18 和 26 中的核心；与兼容的外层外壳相交后，仅保留进制 2 和 26。特别是，此前在进制 14、20、24 和 36 中的有界四步负值现在在所有核心宽度上均成立。这并不排除更长的归一化核心循环，这些仍是一个独立的搜索问题。

## 1. 重复核心更新的规范状态

对于一个宽度为 ell、值为 w 的核心，定义

```math
z=w-b^\ell+b\mathrm{rev}_{b,\ell}(w)+b-1,
\qquad F=z+1+\mathrm{rev}_{b,\ell+1}(z).
```

z 和 F 都必须属于 `[0,b^(ell+1))`。如果其中任何一个失败，该核心转移将不可用；数值的反转相加轨道仍然存在，因此失败并不表示存在回文数。

当像数位串以 `b-1` 开头且以零结尾时，移除这两个数位，并将外壳参数增加一：

```math
A_k((b-1)W0)=A_{k+1}(W). \qquad\text{(1)}
```

对每一对这样的数对重复此操作。内部的前导零保持有效；空核心的值为零且宽度为零。这些连接恒等式对该空数位串仍然成立，其中 `b^0=1` 和反转操作的结果为零。

搜索状态是 `(core value, core width)` 以及累积的非负外壳增量。假设在 h 次映射步骤后相同的核状态重复出现，且累积增量增加为 g>0。每次映射步骤对所有 k>=1 均为精确恒等。因此方程 (1) 得证。

```math
T_b^{2h}(A_k(W))=A_{k+g}(W)
```

对于重复的核心。一个先前的有限核心路径对同一域有效，因为归一化仅会增加 k。要得出利克瑞尔行为的结论，仍需建立外层方程以及两种相位的非回文性。搜索报告仅包含 `verified_core_recurrence`。对于保存的 26 进制 外层数位串，端点不等提供了每条有效路径中每个核心所需的非回文性证明。

## 2. 穷举核心实验

`scripts/search_shell_core_map.py` 枚举每一个固定位数的核心，包括前导和尾随零。其 `four-step` 模式恰好对未归一化的目标 `(b-1)W0` 进行两次映射步骤的检查。其默认模式采用上述归一化方法，并查找任何正增量递推。

```bash
python3 scripts/search_shell_core_map.py

python3 scripts/search_shell_core_map.py --bases 14 20 24 --widths 4 5 \
  --mode four-step --output results/shell_core_width5_returns.json

python3 scripts/search_shell_core_map.py --bases 14 20 24 --widths 4 5 \
  --max-core-steps 64 --output results/shell_core_width5_cycles.json
```

| 搜索 | 进制 | 位数 | 核心 | 结果 |
| --- | --- | --- | ---: | --- |
| 归一化，32 核步数 | 14, 20, 24, 26 | 1--3 | 44,076 | 47 个递推关系，全部为 26 进制；384 个达到步长界限 |
| 四步返回 | 14, 20, 24 | 4--5 | 12,230,640 | 无返回 |
| 归一化，64 核步数 | 14, 20, 24 | 4--5 | 12,230,640 | 无递归； 10,395 达到步骤上限 |

每其他一个核心离开地图的宽度域。在四步搜索中， 3,302,598 核心在两个地图应用中保留有效的宽度，但未能通过指定的返回身份。这些是核心数位串的计数，而不是数值轨道的类别。每个核心步骤对应两个反转相加步骤，因此 64 步界限代表在指定核心架构内最多 128 次反转相加。

在每个进制 2 到 36、位数 1—3 的情况下，进行一个独立的完整四步检查，覆盖 460,425 核心。其唯一成功案例是二进制下的 `01` 和 `101`，以及 26 进制 `6E7`。完整的记录是 `results/cross_base_short_core_returns.json`。通过将 35 个进制显式传递给同一脚本，并加入 `--mode four-step`，即可重现该记录。

这些有限搜索留下了更长的核心、更长的递归序列，以及所有其他架构的开放性。特别是，在进制 14、20 和 24 中寻找外层数位串至今尚未在此处产生一个无限的非回文族。

### 标量追踪短存活性核心

将宽度为 1 至 3 的归一化滤波器提升至 64 个核心步长后，仅剩下 12 个未解决的核心，全部位于 14 进制中；在 20 进制或 24 进制中均无剩余。使用最短保存的外层外壳和 k=3，对其标量轨道进行了 512 次加法检查。没有任何轨道达到回文数，或符合具有周期 ≤24、入口 ≤128 且至少六个完整周期的仿射循环。种子及所有边界均保存在 `results/shell_core_small_scalar_followup.json` 中。

后续内容可从保存的起点中查证：

```bash
python3 - <<'PY'
import json
from lychrelf.cli import trajectory
from lychrelf.core import is_palindrome
from lychrelf.patterns import find_affine_cycle
data = json.load(open('results/shell_core_small_scalar_followup.json'))
for row in data['results']:
    states = trajectory(row['seed_decimal'], row['base'], 512)
    assert not is_palindrome(states[-1])
    assert find_affine_cycle(states, max_period=24, max_start=128) is None
print('Finite follow-up seeds checked:', len(data['results']))
PY
```

## 3. 与直接符号模板搜索相比

单独的命令

```bash
python3 scripts/probe_fixed_boundary_cores.py
```

采用 26 进制，使用已发布的 `U=1N5ELA6C` 和 `V=D59ME5N`，初始连续段长度为三，且所有核心的位数范围从零到三。它探索每个完整起始模板的最多 16 条精确符号边。所有三个提案样本都必须后接一个通用多项式恒等式；仅样本本身无法证明某一步骤。

存在 18,279 模板：47 个已被认证， 17,597 在连续段形状变化处停止，635 个达到步骤边界。每一个成功恰好与已知的 26 进制 尾部对齐。一位核心的 `2` 和两位核心的 `34` 是较短的入口核心；三位数搜索包含 45 个成功案例。没有一个定义了在记录的对齐关系下不同的最终家族。

成功的核确实与在宽度 1 至 3 上通过独立的归一化核计算所发现的完全相同的 47 个核一致。这是通用多项式方法与特定核代数之间的一个有用对比。它们的失败数量无需一致：一种方法限制了标准仿射连续段形状，而另一种方法则限制了核的宽度以及特定的两步形式。

所有对齐都保存在 `results/base26_fixed_core_alignments.json` 中。以下命令重新认证周期提案，重新计算对齐，并比较成功的核集合：

```bash
python3 - <<'PY'
import json
from lychrelf.families import equivalence_witness
source = json.load(open('results/base26_fixed_boundary_cores.json'))
control = next(e for e in json.load(open('results/known_examples.json'))['known_examples']
               if e['base'] == 26)
expected = set()
for record in source['certificates']:
    phases = record['certificate']['proposal']['phases']
    assert equivalence_witness(26, control['pattern']['phases'], phases) is not None
    core = record['core']
    expected.add((len(core), sum(d*26**i for i,d in enumerate(core[::-1]))))
normalized = json.load(open('results/shell_core_small_cycles.json'))
actual = {(r['width'], hit['core_value']) for r in normalized['rows']
          if r['base'] == 26 for hit in r['accepted']}
assert actual == expected and len(actual) == 47
print('Exact tail alignments and matching successful cores:', len(actual))
PY
```

核心-映射算术与归一化也与 `tests/test_shell_core_map.py` 中的独立数位引擎进行验证，包括五个进制、保存的外层解、小外壳长度，以及完整的 `2 -> 34 -> 6E7 -> DGFD -> P6E70` 入口与返回序列。
