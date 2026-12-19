# Carry tables close a spatial boundary, but not temporal evolution

## Result and the position of the summarized center

Exact carry records explain why the base 515 five-pair transients cannot
be modeled by the first unmatched pair and a six-bit center table alone.
The strongest collision occurs when the two previously studied kernels
gain their fifth matching pair: they have identical available local
carry data, but produce different new first unmatched sums and different
successor center tables.

The position of the summarized word matters. Write the source as

```
matched exterior pairs, defective pair, inner tail.
```

Let `k` count the matching exterior pairs and let `s` be the sum of the
defective pair. Let `C` be the remaining center **including** that pair,
and let `I` be the inner tail **after removing** that pair. Thus C has
width `n-2k`, while I has width `n-2k-2`.

Supplying the prescribed exterior pairs including the defective pair,
together with `Phi_I`, is sufficient for their exact one-step output.
This result is fully consistent with the spatial carry interface. The
counterexamples concern the next time step: this information does not
determine the newly exposed radial sum or the next inner table.

## Exact six-bit convention

For a retained-width word C of width w, including an empty word, define

```
epsilon_alpha = floor((C+R_w(C)+alpha)/b^w),
V_alpha       = (C+R_w(C)+alpha) mod b^w,
eta_alpha_beta = floor((V_alpha+R_w(V_alpha)+beta)/b^w),
Phi_C = (epsilon_0,eta_00,eta_01,epsilon_1,eta_10,eta_11).
```

Both incoming carries alpha and beta range over zero and one. The first
sum is allowed to overflow its local width in this summary; its overflow
is recorded by epsilon. This local boundary calculation is distinct
from asserting that the standalone Q map of C is defined.

All bit strings below use exactly this order. For example, `100100`
means that both first-addition input carries produce outgoing carry one,
while either second-addition input carry produces outgoing carry zero.

The checker also records the actual carry arrays `c_i` and `e_i` for
`x+R_n(x)` and the subsequent incremented sum. At the defective pair k,
the two carries arriving from the inner tail are

```
D=c_(n-1-k), F=e_(n-1-k).
```

It records the complete raw source and target states as well, so failure
of a compressed time update cannot be attributed to omitting an actual
carry at this column.

## The actual fifth-pair birth collision

Both sources belong to the previously reconstructed base 515 trajectories.
The base has `L=120`, and S starts with
`[512,519,504,534,474,594]`.

| Quantity | K4(225), time 153 | K4(147), time 161 |
| --- | ---: | ---: |
| Retained width | 157 | 165 |
| Matching prefix k | 4 | 4 |
| First unmatched sum s | 217 | 217 |
| Phi_C, including the defect | 000000 | 000000 |
| Phi_I, after the defect | 100100 | 100100 |
| Actual incoming inner bits D,F | 1,0 | 1,0 |
| Complete raw source | (1,0,0,0,38) | (1,0,0,0,38) |
| Complete raw target | (0,1,0,0,436) | (0,1,0,0,436) |
| Next matching prefix | 5 | 5 |
| Next first unmatched sum | 621 | 441 |
| Next unmatched-center table | 100100 | 011011 |
| Next inner-tail table | 011011 | 000000 |

The common defective column is repaired in both cases. The next radial
sum comes from deeper digits, which are not encoded by the supplied
boundary tables. The first trajectory retains five matching pairs from
time 154 through 159. The second retains them only at time 162.

An earlier collision has the same mechanism: K4(225) at time 34 and
K4(147) at time 20 both have

```
(k,s,Phi_C,Phi_I) = (0,255,000000,100100),
raw source = (0,0,1,0,0),
raw target = (0,1,0,0,511).
```

Both acquire one matching S pair, but the new first unmatched sums are
990 and 686. Their next unmatched-center tables are 111111 and 100100.
These trajectory collisions have different retained widths; the next
section removes that possible qualification.

## A canonical counterexample with equal retained widths

Consider the following two canonical width-three sources in base 515,
with digits listed least significant first:

```
C0 = [128,300,127] = 33838203,
C1 = [128,350,127] = 33863953.
```

Both have `k=0`, `s=255`, `Phi_C=000000`, and `Phi_I=100100`.
Both have actual inner bits `(D,F)=(1,0)`, raw source `(0,0,1,0,0)`,
and raw target `(0,1,0,0,511)`. Their next states are exactly

```
Q(C0) = [512,170,511,0],
Q(C1) = [512,370,511,0].
```

Both gain one matching pair. The next first unmatched sums are 681 and 881,
and the next unmatched-center tables are 100100 and 111111. Therefore
adding retained width, both current tables, and the complete current
raw column still does not determine the next first-unmatched state for
all finite sources.

These two canonical sources are constructed controls. Reachability from
a K3 or K4 kernel is not asserted. No equal-width divergent collision
was found within the two fixed kernel trajectories themselves.

## What can fail even before updating the next table

Using `Phi_C` at the center including the defect, without `Phi_I`, loses
information even about the immediate next prefix length. For example,
in the single K4(225) trajectory:

| Time | k | s | Phi_C | Phi_I | Next prefix |
| ---: | ---: | ---: | --- | --- | ---: |
| 57 | 1 | 776 | 111111 | 100100 | 1 |
| 66 | 1 | 776 | 111111 | 011011 | 2 |

The same `(k,s,Phi_C)` can either retain or repair its first defect.
The table of the actual inner tail distinguishes these cases. This is
why an exterior Q interface must put the defect among its supplied
source pairs and summarize the remaining tail.

Across the 482 source states of the two trajectories at times 0 through 240:

| Retained summary | Distinct states | Repeated groups | Different next prefix groups | Different next unmatched-sum groups |
| --- | ---: | ---: | ---: | ---: |
| k,s,Phi_C | 321 | 85 | 3 | 27 |
| k,s,Phi_I | 376 | 67 | 0 | 5 |
| k,s,Phi_C,Phi_I and full raw column | 376 | 67 | 0 | 5 |

In the strongest summary, four repeated groups also have different
next unmatched-center tables, and 36 have different next inner-tail
tables. The absence of a next-prefix collision for the stronger summary
is a statement about these samples, not a universal closure theorem.

## Tables actually attained in the trajectories

Every radial cut, including empty centers, was checked: 30,246 cuts in
total. Ten different tables occur.

| Phi | Number of cuts |
| --- | ---: |
| 011011 | 11436 |
| 100100 | 11230 |
| 000000 | 3732 |
| 111111 | 3574 |
| 001101 | 242 |
| 011000 | 10 |
| 100111 | 10 |
| 111100 | 8 |
| 000011 | 3 |
| 100101 | 1 |

The 242 occurrences of 001101 are empty centers. A short sensitive witness
is the center `[273,498]` at K4(225), time 178, cut 90; its table is 100101.
Thus dependence on incoming bits does occur deeper inside these actual
orbits, even though the first-unmatched and adjacent-tail tables in the
sample have insensitive outputs.

At a stationary cut `0<=j<=k`, the exterior j pairs agree with S.
There are 1,636 such cuts. Their inventories are 011011:871,
100100:617,000000:87,111111:61. These are finite attained-state
inventories, not classifications of all possible tables.

At the graph horizons, the recorded defect states are:

| Kernel and time | k | First unmatched sum | Phi_C | Phi_I |
| --- | ---: | ---: | --- | --- |
| K4(225),239 | 0 | 511 | 011011 | 111111 |
| K4(225),240 | 0 | 510 | 011011 | 111111 |
| K4(147),239 | 2 | 502 | 011011 | 111111 |
| K4(147),240 | 2 | 500 | 011011 | 111111 |

The horizon tables alone do not distinguish the two different defect
positions or determine their subsequent evolution.

## Verification and limits

The [checker](../scripts/verify_valthree_carry_summary_collisions.py)
reconstructs 482 complete Q maps using literal carry columns and checks
each against integer reversal and addition. It independently computes
every six-bit table at all 30,246 radial cuts using integer arithmetic,
and checks that the actual incoming carries select the observed outgoing
carries. All raw column equalities are checked at the first defect.

The [report](../results/valthree_carry_summary_collisions.json) includes
all time records, every cut table, complete literal collision witnesses,
word hashes, and the source binding.

```
python3 -B scripts/verify_valthree_carry_summary_collisions.py
```

This package disproves deterministic temporal closure of the listed
compressed states. It preserves the exact spatial-boundary sufficiency
of the carry table. It does not resolve the five-pair graph-horizon
conjecture, construct an infinite auxiliary orbit, or prove anything
new about ordinary Lychrel numbers. No earlier file is changed.
