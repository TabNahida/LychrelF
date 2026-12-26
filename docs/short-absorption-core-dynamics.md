# Short absorption phases and a universal reset identity

**English** · [简体中文](short-absorption-core-dynamics.zh-CN.md) · [Topic index](topics.md)

## 1. What this investigation establishes

A new search for primitive normalized core cycles need not enumerate
all four-digit cores. In every even base $b=2q\ge4$, a cycle containing
a four-digit phase that absorbs padding must contain a three-digit word

```math
Q_b(d)=\left(d-1+\left\lfloor\frac{2d}{b}\right\rfloor,
                 2d\bmod b,\ d\right),
\qquad\text{(1)}
```

where $d$ is odd and belongs to the already proved endpoint ladder
$`D_b=\{q,\lceil q/2\rceil,\ldots,1\}`$. Thus only $O(\log b)$ seeds
are needed for this restricted arbitrary-period question. Every digit
word in this document is written most significant first, including
leading zeros. Internal code uses the opposite order.

There is also an exact all-parameter reset:

```math
\boxed{N_b^2(Q_b(d))=Q_b(7),\qquad b=4d-2,\ d\ge3.}
\qquad\text{(2)}
```

Both maps are defined; the first absorbs no padding and the second
absorbs one pair. The specialization $d=7,b=26$ recovers the known
two-core-step cycle. Equation (2) does not create a cycle for every
parameter: its target $Q_b(7)$ usually has a different future from
$Q_b(d)$.

A complete reduced-seed list in the 223 outer-compatible bases through
2000 contains 1133 seeds. The initial bounded run found only the known
binary and base-26 cycles, 1044 terminal failures, and 87 explicitly
unresolved 1024-step prefixes. All 910 seeds with $`d>1`$ were resolved:
909 failed and $(b,d)=(26,7)$ returned. No such seed took more than ten
valid maps before its reported outcome. That bound is an observation
over the stated finite base list, not an all-base theorem.

Targeted follow-ups resolved four more bases but left `021` in base
1634 unresolved after 8190 valid maps, at width 8193. No new primitive
cycle was found. The long prefix is not an infinite-orbit certificate.

## 2. Definitions and cycle phase selection

For a width-$`n`$ core $W$, let

```math
Z=W+bR_n(W)+b-1-b^n,\qquad
F(W)=Z+R_{n+1}(Z)+1.
\qquad\text{(3)}
```

The required domain is $`0\le Z<b^{n+1}`$ and $`F(W)<b^{n+1}`$.
Let $E(W)=(b-1)W0$ and let $N(W)$ normalize $F(W)$ by removing
every exterior E pair. Leading zeros are retained in all other cases.

The existing [endpoint theorem](core-endpoint-dynamics.md) implies
that any normalized cycle member has nonzero last digit $d\in D_b$
and first digit either $d-1$ or $d$. A step that absorbs padding can
only start with last digit $q$. Every cycle has such a step: summing
width changes $1-2a$ over a cycle of $m$ maps gives $`m=2\sum a>0`$.

Every cycle member also satisfies the previously proved checksum

```math
W\equiv(-1)^n\pmod{b+1}.\qquad\text{(4)}
```

These are necessary conditions only. They are enough to obtain the
following exact short-phase reduction without fixing the cycle period.

## 3. Absorption phases of widths one through three

An empty core is not a normalized image. A one-digit cycle member
would need digit $b$ by (4), which is impossible.

At width two, the last digit of an absorption phase must be $q$ and
the first digit $q-1$ or $q$. Equation (4) leaves only $(q-1,q)$.
Its intermediate word is $(q-1,b-1,q-1)$, so its raw image has last
digit $b-1$, removes no padding, and cannot have a further valid map
because $`b-1>q`$. Thus it is not an absorption phase on a cycle.

At width three, write a possible word $(h,t,q)$ with
$`h\in\{q-1,q\}`$. The checksum is $h-t+q\equiv-1\pmod{b+1}$.
For $h=q-1$ no legal $t$ works. For $h=q$, the only solution is
$t=0$. The word $(q,0,q)$ also maps without absorption to a word
ending in $b-1$, so the next map fails.

Consequently every normalized cycle in an even base at least four
has all its absorption phases at width at least four. This statement
does not give a lower bound of four for every phase: the known base-26
cycle alternates widths three and four. Binary is an explicit small
exception, retained as a positive computational control.

## 4. Complete four-digit absorption calculation

Write the candidate $(h,a,c,q)$. Reducing modulo $b+1$ gives

```math
-h+a-c+q\equiv1\pmod{b+1}.
```

For $h=q-1$, the digit bounds force $a=c$. For $h=q$, they force
$a=c+1$. Thus the entire candidate list is exactly

```math
A_t=(q-1,t,t,q),\quad 0\le t<b,
\qquad
B_t=(q,t+1,t,q),\quad0\le t<b-1.
\qquad\text{(5)}
```

The following computation includes the valid-domain carries; it is
not an inference from a digit pattern observed in a few bases.

### 4.1 The A branch

The low column of the first addition has digit $q-1$ and outgoing
carry one. The next two column totals are $t+q$ and $2t+c_1$,
where $c_1$ is the carry from $t+q$. The fourth column total is
$q-1+t+c_2$. Its outgoing carry is one exactly when $t\ge q$.

For $`t<q`$, that top carry is zero. The two exterior intermediate
digits are both $q-1$, so the output last digit is $b-1$ and no
padding is absorbed. The next map fails by the endpoint bound.

For $t\ge q$, both interior carries are one. The exact intermediate
word is

```math
Z=(q,\ t-q,\ 2t+1-b,\ t-q,\ q-1).\qquad\text{(6)}
```

Put $d=2t-b+1$, an odd digit with $`1\le d<b`$. The second addition
starts with an exterior sum $b-1$ and incoming increment one, so its
low digit is zero and its next carry is one. The next digit is $d$,
with carry zero. Its middle total is $2d$, with carry
$k=\lfloor2d/b\rfloor$, and the next high digit is $d-1+k$.
The top digit is $b-1$. Hence

```math
F(A_t)=E(Q_b(d)),\qquad N(A_t)=Q_b(d),\quad d=2t-b+1.
```

The output has exactly one removable pair because $`d>0`$.

### 4.2 The B branch

Now the first interior totals are $t+q+1$ and $2t+2+c_1$, and the
fourth total is $q+t+c_2$. Its top carry is one exactly when
$t\ge q-1$. Below this threshold the same last-digit-$`b-1`$ failure
occurs. At or above it,

```math
Z=(q,\ t-q+1,\ 2t+3-b,\ t-q+1,\ q-1).\qquad\text{(7)}
```

The identical second-addition calculation gives

```math
F(B_t)=E(Q_b(d)),\qquad N(B_t)=Q_b(d),\quad d=2t-b+3.
```

Again $d$ ranges over the odd digits from one through $b-1$ and
exactly one pair is removed. Conversely, every such odd $d$ occurs
in both branches, at

```math
t_A=q+(d-1)/2,\qquad t_B=q+(d-3)/2.
```

For a cycle, $Q_b(d)$ must itself satisfy the endpoint theorem,
restricting $d$ further to $D_b$. This proves the logarithmic seed
reduction stated in Section 1. A cycle containing a width-four
absorption phase contains one of these seeds **on the cycle itself**;
merely entering some unrelated cycle after a preperiod would not make
the original candidate periodic.

## 5. Why base 26 appears in the reduced family

For an integer $d\ge3$, put $b=4d-2$ and $q=2d-1$. Since $`d<q`$,
the input in (1) is $Q_b(d)=(d-1,2d,d)$. Direct first-column addition
gives

```math
Z=(d-1,\ 3d-1,\ 3d,\ d-1).
```

All four are legal digits because $d\ge3$. The second addition has
low digit $2d-1$ without a carry; its two middle totals are $6d-1$
and $6d$, each giving carry one. Its high digit is $2d-1$. Thus

```math
N_b(Q_b(d))=(2d-1,\ 2d+2,\ 2d+1,\ 2d-1)=B_{2d+1}.
\qquad\text{(8)}
```

The last digit is positive, so there is no normalization in this
first map. Applying the B formula gives

```math
2(2d+1)-(4d-2)+3=7,
```

and proves (2). At $d=7$, the two normalized phases are precisely

```math
(6,14,7)\ \longmapsto\ (13,16,15,13)
\ \longmapsto\ (6,14,7)\qquad(b=26).
```

This is a constructive explanation of the existing base-26 cycle.
It is not an infinite family of successful bases. For example,
$d=13,b=50$ resets to $Q_{50}(7)$, whose future fails after two further
valid maps. The formula deliberately separates a universal transition
identity from an unproved or false recurrence claim.

## 6. Bounded forward search and long-transient deduplication

The initial exploratory scan used the second-image language to filter
endpoint/checksum candidates at widths two through four, with last
digit $q$, in outer-compatible bases from 152 through 500. Of 18123
evaluated candidates, 18099 failed and 24 reached a 512-step cap.
Every capped input mapped after one absorption to `021` in its own
base. The paired A and B candidates were therefore duplicate starting
points for the same future. This observation motivated the proof in
Section 4, rather than a wider brute-force search.

A first scalar follow-up failed while converting a long intermediate
integer to decimal text, at Python's default 4300-digit limit. That
software exception was not classified as mathematical termination.
The durable implementation uses exact digit columns and exact byte
equality for recurrence detection; it never serializes huge decimal
integers. Leading zeros remain in the equality key.

The durable survey selects every outer-compatible base at most 2000
from `results/outer_base_arithmetic_bases2_20000.json`. Its hash is saved
with the results. It enumerates every odd endpoint-ladder digit in each
base, with per-orbit caps of 1024 steps, width 2048, and three seconds.
Resource checks occur between complete steps. Every selected seed is
evaluated; no base-level population sample is substituted.

| Initial survey result | Seed count |
| --- | ---: |
| Terminal image overflow | 1044 |
| Known primitive two-core-step cycle | 2 |
| Unresolved at 1024 valid steps | 87 |
| Total | 1133 |

All 87 unresolved seeds have $d=1$, hence are `021`. The two positive
controls are $(b,d)=(2,1)$ and $(26,7)$; their cycles are checked exactly.
The initial run does not assert that `021` is eventually terminating
in every base.

An attempted backward-language shortcut did not remove this seed.
Exploratory complete third-image closures accepted `021` in bases
2, 4, 6, 8, 10, 14, 20, 24, 26, and 36. Those observations are not an
all-base theorem and are not used by the forward-orbit certificates.
They explain why the existing third-image filter was not treated as
a resolution of the last-digit-one plateau.

The new four-step core constructions found by the separate unrestricted
carry search motivated targeted `021` follow-ups. A base-326 long
transient was also included because it had reached the earlier cap.
Each follow-up had caps of 8192 steps, width 8192, and ten seconds:

| Base | Outcome | Valid steps | Maximum visited width |
| --- | --- | ---: | ---: |
| 326 | terminal image overflow | 4550 | 4553 |
| 950 | terminal image overflow | 195 | 198 |
| 1010 | terminal image overflow | 3767 | 3770 |
| 1106 | terminal image overflow | 2599 | 2602 |
| 1286 | terminal image overflow | 60 | 63 |
| 1502 | terminal image overflow | 2095 | 2098 |
| 1538 | terminal image overflow | 21 | 24 |
| 1634 | unresolved width limit | 8190 | 8193 |

These are core-map counts, not ordinary reverse-add counts. A successful
map may cross the width cap, so the retained final width can exceed it
by one. None of these follow-ups absorbs padding: their visited widths
are the initial width three plus the number of successful maps.

Replacing the four newly resolved initial cap records by their follow-up
outcomes leaves 83 unresolved bases and 140 fully classified reduced
seed sets. Of the completed sets, 138 have no cycle meeting a width-four
absorption phase; the other two contain the known binary or base-26
cycle. These exclusions allow arbitrary cycle periods and later widths
but require such a short absorption phase. In particular they do not
contradict the newly found wider cores in bases 950, 1010, 1106, 1286,
1502, and 1538.

## 7. Independent validation and reproducibility

```sh
python3 scripts/probe_short_absorption_cores.py
python3 scripts/validate_short_absorption_cores.py
python3 -m unittest discover -s tests -p test_short_absorption_cores.py -v
```

The full outcomes, including complete terminal digit words and absorption
events, are saved in `results/short_absorption_core_orbits.json.gz`.
The readable summary is `results/short_absorption_core_orbits.json`.
The independent audit is `results/short_absorption_core_validation.json`.

The production map uses the shifted-column expression (3). The validator
uses a different exact identity: complement the input, append a high
zero, apply incremented reverse-add, complement, and apply incremented
reverse-add again. The first overflow rejects the intermediate domain;
the second rejects the final image width. This recomputes every saved
successful transition and terminal failure without the production map.
Small complete word populations are additionally compared with the
existing scalar integer implementation, including width zero.

The validator also checks every A and B parameter in each even base
from four through 200, the reset identity for $3\le d\le1000$, exact
reduced-seed coverage, both primitive cycles, all absorption counts,
and each declared cap. The tests protect the all-base formulas, known
positive cycle, a terminating seed, and a deliberately capped prefix.

The saved audit passed 90578 complete scalar-word comparisons, 20097
four-digit reduction cases, 998 reset-identity cases, and 166506 saved
successful transitions. It separately checked 1051 terminal failures,
two primitive cycles, and 88 capped prefixes; the last counts include
the eight follow-up records as well as the initial survey, so resolved
follow-ups can overlap earlier capped prefixes. All three focused
unit tests passed.

A separate conceptual review rechecked Sections 3--5, including both
thresholds, legal digit ranges, exactly one absorbed pair, and the
parameter reset. It confirmed that the logarithmic reduction is scoped
to cycles containing a four-digit absorption phase, rather than to all
core cycles.

The next mathematical obstacle in this reduced search is the long
last-digit-one plateau of `021`, or a reduction of wider absorption
phases. Increasing a trajectory cap alone would not supply an
inductive self-similarity proof.
