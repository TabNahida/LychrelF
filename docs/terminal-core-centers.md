# Streaming the final core-center equations

The specified four-half-step returning core is now classified through
width 17 over every integer base, without a numerical base cutoff.
Exactly fifteen bases accept at these widths. The new bases 52866 and
4073906 first accept at widths 16 and 17 respectively. In the latter
base, a compatible outer word gives an independently certified infinite
family of ordinary Lychrel numbers.

The method avoids storing a frontier that has no relevant successors.
This note proves that reduction, records a failed preliminary use of the
dyadic sieve, and gives the complete result and independent replay.
The reduction applies to every requested finite width; this completed
calculation establishes no classification beyond width 17.

## 1. The final layer is a query, not a necessary stored frontier

The [symbolic carry elimination](parametric-core-layers.md) maintains a
state `(p,t,cL,cR,dL,dR,eL,eR,hL,hR)` and an exact base domain. The domain
is an interval intersected with one arithmetic progression. At folded
depth d, an odd center gives core width `2d+1`. A legal outgoing edge
can give an even center of width `2d+2`; its target state can give an
odd center of width `2d+3`.

Let N be the requested maximum width. At a depth with `2d+3 >= N`,
enumerate every legal outgoing edge and test the following centers
immediately:

1. The source odd center at width `2d+1`.
2. The edge's even center at width `2d+2`, if that width is at most N.
3. The target odd center at width `2d+3`, if that width is at most N.

The target need not be stored after these tests. No successor of that
target can produce a core of width at most N: its next even center has
width `2d+4 > N`. This observation is an exact finite-depth reduction,
not a rule for deleting states from an unrestricted all-width graph.

Earlier layers retain one parent per identical state and exact domain,
as before. This preserves existence because all future equations depend
only on those data. Every possible terminal edge from every retained
source is visited, so any accepted continuation at the requested width
is still tested. Conversely, a recorded terminal acceptance is checked
against its exact domain and yields a full legal carry path. The old
integer reconstruction then supplies an actual core. These two directions
prove equality of the accepting base sets before and after streaming.

Distinct terminal edges may reach an identical state. Retaining both
acceptances is harmless for existence and minimum-width classification;
this method does not claim an enumeration of distinct core words.
Minimum width is obtained only after all required layers and terminal
queries have completed. A partial run reports shortest saved widths,
without claiming that they are minima.

## 2. Exact center equations and reconstruction

An odd center at `(p,t,cL,cR,dL,dR,eL,eR,hL,hR)` requires

```text
cL=cR, dL=dR,
y=2t+eL-b*eR in [0,b-1],
2y+hL-b*hR=p.
```

The last equality and the digit bound are intersected with the exact
base domain, using affine rational arithmetic. Even acceptance retains
the original four carry equalities and equality of the new low and high
core digits. All transitions retain every intermediate digit inequality
and integrality condition; streaming changes their scheduling only.

If the new target lies at depth d+1, its path has d+2 low digits and d+1
high digits. Concatenating the high digits with all reversed low digits
gives odd width `2d+3`. Omitting the duplicated center low digit gives
even width `2d+2`. This explains why both center parities can be decided
from one outgoing edge without another expansion.

The universal arithmetic theorem excludes bases outside `b=2 mod4`.
The producer starts with all four exact boundary states on that entire
progression, with no numerical base cutoff. Its acceptance values also
obey the independently proved `b!=1 mod3` condition. No finite base
sample replaces the symbolic base domain.

## 3. Why a density sieve initially made the search larger

The first attempt used the [dyadic exclusions](dyadic-core-base-sieve.md)
and the modulo-three obstruction to partition the residual search into
68 progressions modulo 768, with base 26 retained separately. The
partition is mathematically exact, but its density advantage did not
translate into a smaller symbolic frontier.

A generic carry path already has a sparse dyadic base progression.
Intersecting it with `b!=1 mod3` usually produces two surviving
progressions, duplicating the same affine state. The dyadic impossible
classes also die naturally under the original local constraints, so
their removal can save little at deeper layers. A smaller density of
possible bases is therefore not a bound on the number of symbolic
state/domain pairs.

The unchanged one-million-next-state threshold stopped this first run
at depth seven, after 251,190 of 527,291 source states. It generated
1,000,004 next states before the next atomic threshold check. The
preceding depth counts were 272, 1,090, 2,445, 4,252, 10,363, 35,066,
and 133,614. The run took 155.672 seconds and remained below its
180-second time limit. Its final depth is partial, so it provides no
classification at widths 15 through 17 and does not replace the frozen
complete width-fifteen result.

The exact failed-attempt source and report are retained as
`scripts/search_sieved_core_layers.py` and
`results/sieved_core_layers_width17.json`. Their status explicitly says
incomplete. The recorded accepting paths remain positive evidence, but
their shortest saved widths are not promoted to general minima.

The terminal method instead starts with the original four states. It
keeps the existing one-million-state threshold and 180-second time
budget, and removes the need to store the final layer by the argument
in Section 1. It does not infer any all-width result from this change.

## 4. Evidence and audit design

The producer is `scripts/search_terminal_core_layers.py`. Every stored
frontier has the same canonical state/domain fingerprint as the earlier
method. At the terminal layer, each exact source, target, domain, high
digit, and two center results contributes to a multiset fingerprint:
the sum modulo `2^256` of its SHA-256 value, together with a separate
query count. This allows replay in an independent enumeration order.
Hashes audit transcription and inventory; the transition equations and
complete enumeration establish the mathematical statement.

The independent script `scripts/validate_terminal_core_layers.py`
imports neither the new producer nor the eliminated successor generator.
It uses the original enumeration of all 256 carry assignments, rebuilds
every preterminal frontier, and reconstructs every terminal center.
Accepted paths are also replayed with separate integer carry equations
and unrestricted integer four-half-step arithmetic. The existing
independent audit of affine interval/progression operations remains a
dependency, as in the previous width-fifteen classification.

Three focused tests compare all saved words at both even and odd maximum
widths one through six with the retained-frontier method, and check that
either state or time caps forbid a complete/minimum-width claim. The
broader all-base result requires the complete production run and its
independent replay, not these small-width controls alone.

## 5. Complete width-seventeen classification

For the specified return equation, the following table is the complete
list of bases admitting a core of width at most 17. The second column
is its minimum width within this architecture, not the minimum length
of an ordinary Lychrel seed.

| Base | Minimum core width |
| ---: | ---: |
| 2 | 2 |
| 26 | 3 |
| 50 | 7 |
| 98 | 14 |
| 146 | 5 |
| 482 | 8 |
| 1010 | 15 |
| 1106 | 12 |
| 1286 | 7 |
| 2906 | 15 |
| 27026 | 13 |
| 34706 | 11 |
| 51326 | 15 |
| 52866 | 16 |
| 4073906 | 17 |

The stored source frontier sizes at depths zero through seven are
`4, 46, 252, 1061, 4225, 16712, 66165, 263356`, totaling 351,821
source states. The search checks 1,402,622 legal edges, including
1,050,805 terminal odd-center queries. It saves 296 accepting paths;
these need not be distinct words. The production run completes in
126.695 seconds, below the unchanged 180-second budget. Its largest
stored frontier has 263,356 states, below the unchanged one-million
next-frontier threshold. Terminal targets are queried and discarded
exactly as proved in Section 1, never silently truncated.

One width-16 witness in base 52866, most significant digit first, is

```text
[13216,3304,7435,10119,40938,10751,45977,40952,
 40952,45977,10752,40939,10118,7434,3304,13217].
```

One width-17 witness in base 4073906 is

```text
[1018477,254618,3628322,3580581,3345852,748941,1454359,
 3835264,2018692,3835264,1454359,748940,3345853,3580581,
 3628322,254618,1018477].
```

The independent replay checks every frontier and terminal query with
the original 256-carry generator. Sixteen worker processes receive
disjoint source partitions. Taking the union of their target sets and
summing their counters and multiset digests reproduces the serial
enumeration. This replay finishes in 199.891 seconds; the producer's
180-second discovery budget was not a validator time limit. It also
rechecks all 296 positive integer returns and their 1,942 carry-path
edges, and agrees with the frozen complete width-15 classification.

An earlier serial validator was deliberately interrupted after completed
depths zero through four to replace it with this partitioned replay.
Its source, partial log, and exit-130 attempt record are retained as
`results/terminal_core_serial_validator_source.txt`,
`results/terminal_core_serial_validation.log`, and
`results/terminal_core_serial_validation_attempt.json`. The interrupted
attempt supplies no complete validation conclusion.

```bash
python3 scripts/search_terminal_core_layers.py --maximum-width 17
python3 scripts/validate_terminal_core_layers.py
python3 -m unittest tests.test_terminal_core_layers -v
```

The complete producer and validator artifacts are
`results/terminal_core_layers_width17.json` and
`results/terminal_core_layers_validation.json`. An
[independent conceptual review](terminal-core-centers-review.md)
checks the completeness argument separately.

## 6. From a returning core to an ordinary Lychrel family

A core acceptance alone does not assert that a compatible outer shell
exists. For base 4073906, the outer arithmetic criterion does hold:
modulo `8147819`, the element -2 has order `3896772`, and its power
`3104802` equals 3, while -1 is absent from its cyclic subgroup. The
resulting shortest outer prefix has width 791970. The
[complete family construction](base4073906-shell-family.md) specifies
every digit, proves four all-parameter ordinary reverse-and-add
identities, and proves nonpalindromicity from unequal endpoints.
Its first seed has 1,583,958 base-4073906 digits.

The other new base has a different outcome. Modulo `105739`,
`(-2)^25780=1` but `3^25780=54160`, so 3 cannot be any power of -2.
Thus base 52866 fails this outer architecture at every exponent, even
though its returning core exists. Other outer architectures and larger
core widths remain separate research questions.
