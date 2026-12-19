# Finite branch-run bounds and the role of padding rank

## 1. Statements

Use the broad base-122 map Fhat and exact residual image language L from
[the padding-rank theorem](base122-padding-rank.md). A defined map has
branch one when its second addition overflows the retained source width
(the narrow branch), and branch zero when that addition does not overflow
(the broad-only branch). An undefined map has neither label.

Every actual L-source of retained width at least four has at most **ten
consecutive broad-only maps**. This holds before any eventual recurrent
region has been reached, and does not require rank zero. The bound is
sharp: the actual L-source with width four and radial pairs (159,61)
attains ten such maps and then takes the narrow branch.

Every actual L-source of width at least eight and U-rank zero has at
most **26 consecutive narrow maps**, as independently reconstructed in
[the combined rank-zero graph](base122-rank-zero.md). After an infinite
projected path enters that graph's recurrent region, its stronger bound
is seven. No actual sharpness claim is made for the finite bound 26.

The rank-zero hypothesis is essential. An actual L-source of rank one
has 95 consecutive narrow maps. None of these branch bounds is a bound
on total broad-map lifetime: a broad orbit may switch branches and
continue. No infinite finite-center orbit is constructed or excluded
by this note alone.

## 2. A two-coordinate broad-only obstruction

For retained width n, M=122^n, write

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h),n+1), 0<=h<M.

Branch zero means h+R_n(h)<M. Its outer carry state is (1,1,0,0,9).
For state (a,d,e,f,p), pair sum s and inward bits A,D,E,F, calculate

    u=s+a-122A, v=s+D-122d,
    low=u+v+e-122E, high=u+v+F-122f.

All four quantities must be base-122 digits. The output pair is
242-low-p and the next state is (A,D,E,F,high). These equations retain
all sixteen inward carry choices, rather than assigning a carry from
an unclosed infinite ray.

The full one-pair branch-zero relation has 243 labelled arcs. Exactly
two symbols can belong to an infinite path in that finite relation:
158 and 159. The four retained carry arcs are

    158 -> 159, terminal (1,1,0,0,74) or (1,1,0,1,75),
    159 -> 158, terminal (1,0,0,0,75) or (1,0,0,1,76).

Expanding these complete carry paths by one more source pair gives
972 labelled arcs. Its source/output word graph has no cyclic component
and no vertex with an infinite path. The apparent one-coordinate cycle
therefore cannot support an arbitrarily long branch-zero run.

## 3. A finite rank valid for every eligible center

Partition pair prefixes by their first failure to lie in the live sets
above. A first symbol other than 158 or 159 already determines a class.
Otherwise the first two symbols determine it, because the second live
set is empty. These shortest failing prefixes form a prefix-free
partition of all words with at least two pairs.

Retain only classes whose exact L inverse frontier is nonempty. Reading
from I_9 gives 122 one-pair classes and 248 two-pair classes, for 370
classes in total. This is necessary compatibility of a prefix; it is
not a claim that every prefix closes a finite center.

For every class, process all its branch-zero column paths. Discard an
output prefix only if its L inverse frontier is empty, then classify
its first failing prefix. The complete quotient has 492 distinct edges
and no directed cycle. Give a sink rank zero and every other vertex
one plus the maximum successor rank. The largest rank is ten.

For example a longest necessary quotient path is

    (159,60), (158,166), (159,78), (158,130), (159,150),
    (157), (161), (153), (169), (137), (201).

Every actual L-source of width at least four has exactly one class.
Each actual broad-only map projects to a quotient edge: its source
and output both belong to L, its two source pairs exist, and its
literal carries are among those enumerated. Rank decreases by at least
one on each such map. Hence ten is a uniform upper bound. The proof
uses no arbitrary terminal-carry realization or upper width cutoff.

The combined rank-zero graph supplies the analogous narrow rank 26
at width at least eight. Its proof additionally excludes the sole
L-compatible live four-pair head P using rank zero. That extra exclusion
is why the narrow theorem cannot be applied to a padded positive-rank
source. Its certificate and successful report are bound dependencies;
their full graph is not reconstructed a second time in this package.

## 4. Literal controls and a failed strengthening

All following sources belong to L with exact central acceptance. Their
complete integer trajectories and branch labels are saved and replayed
by independent literal digit additions.

| Purpose | Source value | Width | Initial branch run | Full broad lifetime |
| --- | ---: | ---: | --- | ---: |
| Sharp broad-only bound | 69009787 | 4 | 10 broad-only maps | 28 |
| Long rank-zero narrow transient | 467020636721267015351 | 10 | 24 narrow maps | 70 |
| Rank-one counterexample | 467020636785735066895 | 10 | 95 narrow maps | 150 |

The first source has radial pairs (159,61). Its eleventh map is narrow,
so the ten-map bound is attained. The second has pairs
(199,109,129,115,127) and rank zero; its long narrow run occurs before
the eventual-region restriction could apply throughout that run.

The third source is U(13739,2), with pairs (199,109,129,116,55).
Its residual source 13739 is itself the actual image Fhat(72,1), so
both residual and padded source lie in L. Its rank is one. This refutes
any attempt to omit rank zero from the 26-map narrow theorem. After the
95 narrow maps its broad orbit continues, eventually terminating after
150 maps. Thus later broad steps cannot all be identified with defined
steps of the original residual center. This finite example does not
decide whether a broader infinite-survival equivalence might hold for
another reason. The eventual constant-rank stripping argument in the
combined graph proof uses only the established conditional identity and
retains the correct inner-domain condition.

A completed preliminary scout appended every radial center of widths
zero through four to V=(199,109,129,115), then filtered exact L acceptance.
There were 89,061 raw residual candidates, and the largest narrow run
observed was 24. This does not exclude an actual run of 25 or 26 at
larger widths. This finite observation is not a premise of either
proved bound. The following short snippet reproduces its declared scope:

```python
from itertools import product
from lychrelf.base122_center_images import accepts, realize
from lychrelf.base122_recurrent_centers import step

maximum = 0
for n in range(5):
    for tail in product(range(243), repeat=n // 2):
        for middle in range(122) if n % 2 else (None,):
            pairs = (199, 109, 129, 115) + tail
            if not accepts(pairs, middle):
                continue
            current, length = realize(pairs, middle), 0
            while (following := step(*current, narrow=True)) is not None:
                current, length = following, length + 1
            maximum = max(maximum, length)
assert maximum == 24
```

## 5. Verification and preservation

The producer uses the frozen forward transition routine and inverse
carry enumerator. The checker reconstructs both raw prefix layers and
every quotient endpoint using the separate Boolean forward-column and
literal-high-digit inverse implementations. Independent sink pruning
checks the whole acyclic rank assignment. It also checks all 251 literal
states and 248 maps across the three complete finite trajectories.
No new producer arithmetic is imported by the checker.

```sh
python3 scripts/certify_base122_branch_runs.py
python3 scripts/validate_base122_branch_runs.py
python3 -m unittest tests.test_base122_branch_runs -v
```

The frozen predecessor is results/ancestry_checkpoint_verification.json,
SHA-256 0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed.
All 3,292 non-overview bindings are preserved. The branch bounds restrict
actual dynamics but do not establish universal termination or ordinary
Lychrel existence. No novelty claim is made.
