# Exact stationary growth obstruction in base 767

## Result

Let Q be the retained-width auxiliary map

    h=c+R_n(c),  Q(c,n)=(h+R_n(h)+1,n+1),  h<767^n.

Its stationary root word S has 66 radial pairs. For every finite source
of initial width n and every defined time t, this note proves

    S-depth(Q^t(C))=k>=1  implies  n>=132+129(k-1).       (1)

Thus all finite-center stationary S growth cycles are excluded, including
cycles that add different positive numbers of blocks on different returns.
This extends the [critical odd results](critical-odd-growth.md) to an
additional base and improves the earlier producer-only threshold 131 to
132. It does not prove termination of every Q orbit or ordinary Lychrel
existence or nonexistence.

## Complete prefix computation

Use exactly the carry equations and language meanings from Sections 2--5
of the linked proof. Set A_0={S}, A_(j+1)=Pre(A_j) minus {S}. Complete
canonical acyclic language automata give the following exact sizes:

| Layer | Number of radial words |
| ---: | ---: |
| A_0 | 1 |
| A_1 | 46116860184273879039 |
| A_2 | 41505174165846491136 |
| A_3 | 147573952589676412928 |
| A_4 | 0 |

S lies in Pre(A_0), and in no Pre(A_j) for j=1,2,3. The union H of
these layers satisfies Pre(H)=H and contains 235195986939796783104 words,
represented by 114 reachable nodes. The saved layers, basin and boundary
languages together require 483 nodes.

Every actual orbit beginning at width at least 132 that reaches S first
does so within three maps. Once S is reached, it cannot leave S and later
return: a first departure followed by recovery would place S in Pre(A_j)
for some j>=1. These are necessary-prefix arguments; no unclosed carry
path is assumed to have a valid finite center.

## Why the nonempty boundary does not establish entry

The exact width-131 preimage of the full width-132 radial language H has
73786976294838206464 words. Its width-130 preimage is empty. This already
excludes eventual S entry from every width at most 130. It does not show
that a width-131 source reaches S: H is a necessary prefix basin, whose
chosen temporal carry continuations need not fit the actual center.

An attempted witness extraction illustrates the gap. The lexicographically
first width-131 boundary word has radial pairs

    381,771,373,786,343,846,223,1085,896,123,136,111,161,
    61,260,1012,1041,982,1100,865,185,12,358,817,281,969,
    1127,811,292,948,20,341,851,213,1105,856,202,1127,812,
    290,952,12,357,819,277,977,1111,843,228,1075,916,83,
    215,1102,1053,862,1053,862,96,859,104,842,139,771,91

and central digit 50. A literal digit replay puts its width-132 prefix
in A_2, but its next prefix leaves H. The replay continued through time
19 without S. That finite trace is exploratory evidence only; the exact
exclusions below prove the stronger statement for every width-131 source.

## Exact finite entry horizons close the gap

Suppose a width-131 source ever reaches S. Its state after one map has
width 132, so the three-map entry bound makes its first S entry occur
at one of times 1,2,3,4. For each such t define the full target language

    E_t = all retained radial words of width 131+t beginning with S.

The remaining center is unrestricted: every pair sum is allowed in
0..1532 and every odd central digit in 0..766. Pull E_t back through
t exact finite Q maps, enforcing both central carry fronts at every
map. All four resulting width-131 languages are empty.

The certificate saves each E_t, every intermediate exact preimage, and
the final empty root. Thus a missing horizon, omitted target suffix,
or premature empty declaration cannot be mistaken for a proof. In
particular, the nonempty necessary H boundary cannot be realized by
actual eventual S entry. Every source of width below 132 is excluded.
The threshold 132 is attained at time zero by S itself, as equation (1)
includes time zero.

## All-width induction

Widths n<132 have depth zero at every defined time. For n>=132, let j
be first S entry on a trajectory that later has depth k. The prefix
argument gives j<=3 and persistence of S through the target occurrence.
The exact two-branch stationary padding law strips that exterior S and
leaves an actual Q center of width

    n+j-132 <= n-129.

If k=1, n>=132 already proves (1). If k>=2, the center has depth k-1
at the target time. Strong induction on initial width gives

    n-129 >= 132+129(k-2),

which is (1). No bounded survival-time assumption is used. Repeating
a finite stationary growth cycle would produce arbitrarily large depth
from one fixed finite initial width, contradicting (1).

## Independent reconstruction and reproduction

The producer reuses the frozen inverse-column language engine. The
checker reuses the separate frozen forward-column engine, enumerating
all 1533 input symbols per carry state and closing the middle with
subtracted carry equations. It reconstructs S independently from the
unique returning fixed-label cycle of the forward graph, without
importing the producer's modular root arithmetic. It rebuilds all
layers, the basin equality, both finite boundaries and all four exact
entry horizons. The unbounded induction above is written mathematics,
not a proof-assistant formalization.

Run from the repository root:

```sh
python3 scripts/certify_base767_growth.py
python3 scripts/validate_base767_growth.py
python3 -m unittest discover -s tests -p 'test_base767_growth.py' -v
```

The package preserves the 1277 non-overview bindings of the frozen
closure checkpoint. The earlier scout through base 1001 is still not
an independently certified theorem for its other listed bases.
