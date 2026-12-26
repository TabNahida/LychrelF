# Searching normalized cores with fixed outer words

**English** · [简体中文](normalized-shell-search.zh-CN.md) · [Topic index](topics.md)

The [base-26 core analysis](base26-core-analysis.md) derives a two-step map
for `A_k(W) = U (b-1)^k W 0^k V`, conditional on explicit outer identities.
This note records searches using that map, including unsuccessful results
in bases with compatible outer words. Core arithmetic, nonpalindromicity,
and equality with a known orbit are kept as separate claims.

The subsequent [core-return automaton](core-return-automaton.md) removes
the width cutoff for the particular two-map return to `(b-1)W0`. Among
bases 2--36 it accepts cores only in bases 2, 18, and 26; intersecting with
the compatible outer shells leaves 2 and 26. In particular, the earlier
bounded four-step negatives in bases 14, 20, 24, and 36 now hold at every
core width. This does not exclude longer normalized core cycles, which
remain a separate search problem.

## 1. A canonical state for repeated core updates

For a width-ell core with value w, put

```math
z=w-b^\ell+b\mathrm{rev}_{b,\ell}(w)+b-1,
\qquad F=z+1+\mathrm{rev}_{b,\ell+1}(z).
```

Both z and F must be in `[0,b^(ell+1))`. If either fails, this core
transition is unavailable; the numerical reverse-and-add trajectory still
exists, so failure is not evidence of a palindrome.

When the image word begins with `b-1` and ends with zero, remove those
two digits and increase the shell parameter by one:

```math
A_k((b-1)W0)=A_{k+1}(W). \qquad\text{(1)}
```

Repeat this operation for every such pair. Internal leading zeros remain
significant; an empty core has value zero and width zero. The concatenation
identities remain valid for this empty word, with `b^0=1` and reversal zero.

The search state is `(core value, core width)` together with the accumulated
nonnegative shell increment. Suppose the same core state repeats after h
map steps and the accumulated increment increases by g>0. Every map step
is an exact identity for all k>=1. Equation (1) therefore proves

```math
T_b^{2h}(A_k(W))=A_{k+g}(W)
```

for the repeated core. A preceding finite core path is valid for the same
domain because normalization only increases k. To conclude Lychrel behavior,
the outer equations and nonpalindromicity of both kinds of phase must still
be established. The search reports only `verified_core_recurrence`.
For the saved base-26 outer words, unequal endpoints supply the needed
nonpalindrome proof for every core in a valid path.

## 2. Exhaustive core experiments

`scripts/search_shell_core_map.py` enumerates every fixed-width core,
including leading and trailing zeros. Its `four-step` mode checks exactly
two map steps against the unnormalized target `(b-1)W0`. Its default mode
uses the normalization above and looks for any positive-increment recurrence.

```bash
python3 scripts/search_shell_core_map.py

python3 scripts/search_shell_core_map.py --bases 14 20 24 --widths 4 5 \
  --mode four-step --output results/shell_core_width5_returns.json

python3 scripts/search_shell_core_map.py --bases 14 20 24 --widths 4 5 \
  --max-core-steps 64 --output results/shell_core_width5_cycles.json
```

| Search | Bases | Widths | Cores | Results |
| --- | --- | --- | ---: | --- |
| Normalized, 32 core steps | 14, 20, 24, 26 | 1--3 | 44,076 | 47 recurrences, all base 26; 384 reach the step bound |
| Four-step return | 14, 20, 24 | 4--5 | 12,230,640 | No return |
| Normalized, 64 core steps | 14, 20, 24 | 4--5 | 12,230,640 | No recurrence; 10,395 reach the step bound |

Every other core leaves the map's width domain. In the four-step search,
3,302,598 cores retain valid widths for both map applications but fail the
specified return identity. These are counts of core words, not classes of
numerical trajectories. Each core step corresponds to two reverse-and-add
steps, so the 64-step bound represents at most 128 additions within the
specified core architecture.

A separate exhaustive four-step check in every base 2 through 36, widths
1--3, covers 460,425 cores. Its only successes are binary `01` and `101`,
and base-26 `6E7`. The complete record is
`results/cross_base_short_core_returns.json`. Reproduce it by passing the
35 bases explicitly to the same script with `--mode four-step`.

These finite searches leave longer cores, longer recurrences, and all other
architectures open. In particular, finding outer words in bases 14, 20,
and 24 has not yet produced an infinite nonpalindromic family here.

### Scalar follow-up of short surviving cores

Raising the normalized filter for widths 1--3 to 64 core steps leaves only
12 unresolved cores, all in base 14; none remain in bases 20 or 24. Using
the shortest saved outer shell and k=3, their scalar trajectories were
checked for 512 additions. None reached a palindrome or fitted an affine
cycle with period <=24, entry <=128, and at least six complete cycles.
The seeds and all bounds are saved in
`results/shell_core_small_scalar_followup.json`.

The follow-up can be checked from the saved seeds:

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

## 3. Compare with direct symbolic template search

The separate command

```bash
python3 scripts/probe_fixed_boundary_cores.py
```

uses base 26 with the published `U=1N5ELA6C` and `V=D59ME5N`, initial
run length three, and all cores of widths zero through three. It explores
up to 16 exact symbolic edges from each whole starting template. All
three proposal samples must be followed by a universal polynomial identity;
samples alone cannot certify a step.

There are 18,279 templates: 47 are certified, 17,597 stop at a run-shape
change, and 635 reach the step bound. Every success aligns exactly with the
known base-26 tail. The one-digit core `2` and two-digit core `34` are
shorter entry cores; the three-digit search contains 45 successes. None
defines a distinct eventual family under the recorded alignment relation.

The successful cores are exactly the same 47 found by the independent
normalized core calculation on widths 1--3. This is a useful comparison
between a general polynomial method and the specific core algebra. Their
failure counts need not agree: one method restricts canonical affine run
shapes, while the other restricts core width and a particular two-step form.

All alignments are saved in `results/base26_fixed_core_alignments.json`.
The following command recertifies the cycle proposals, recomputes the
alignments, and compares the successful core sets:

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

The core-map arithmetic and normalization are also checked against the
independent digit engine in `tests/test_shell_core_map.py`, including
all five bases with saved outer solutions, small shell lengths, and the
complete `2 -> 34 -> 6E7 -> DGFD -> P6E70` entry and return sequence.
