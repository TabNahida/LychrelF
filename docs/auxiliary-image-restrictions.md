# Exact image restrictions for the auxiliary map

## 1. Results and scope

This note concerns the retained-width auxiliary map

    s=c+R_m(c),     Q(c,m)=(s+R_m(s)+1,m+1),
    domain: 0 <= c < b^m and s < b^m.

It establishes an exact finite-state recognizer for radial Q images in
every base b>=2. A radial image means that at least one legal digit split
of the stated pair sums is a literal Q output. It does not require the
canonical split to be an output. Leading zeros are retained throughout.

In base nineteen, put S=(16,23,9). After reading S once, the recognizer
has exactly four possible states. Reading S again returns exactly that
same set. Consequently, for every finite radial center C and k>=1,

    S^k C is a radial Q image  <=>  S C is a radial Q image.       (1)

This is an exact all-padding-count image theorem. It is different from
the forward padding theorem: its target may have any Q predecessor,
not necessarily a predecessor with an S exterior.

The later [stationary growth obstruction](auxiliary-growth-returns.md)
proves that every finite orbit starting at width m satisfies

    Q^t(C) begins S^k and t>=2  =>  m>=6k.

It follows that no cycle of growth returns Q^(6q)(C)=S^q C', q>=1,
exists at any finite width, including cycles mixing different q. The
sum of the q values along a growth path is at most floor(m/6), and
every q-block return factors into q six-map one-block returns. Wider
or longer searches for cycles in this exact S architecture are therefore
closed by that theorem.

The image language remains an exact description of possible Q outputs
and a tool for studying other structures. Before the growth obstruction,
its necessary restriction reduced the proposed cycle search. It does
not permit removing ineligible sources when listing *all* one-way
growth edges, which can exist even though cycles are impossible.

A separate elementary example shows why infinite Q survival must be
kept distinct from ordinary reverse-and-add: in base four the all-ones
words form an infinite Q orbit from the finite seed (1,1). Every word
on that auxiliary orbit is palindromic. No ordinary Lychrel assertion
follows without a separate exterior embedding.

## 2. Exact inversion of one paired column

Write a Q target as a word of width n=m+1. Its highest digit t is zero
or one. Remove that digit temporarily; the remaining m-digit word is
the second addition's low block. Its exterior carry pair is (1,t).
The first addition's exterior carry pair is (0,0).

At a paired position of the m-digit block, let the second-addition
outside carries be (alpha,beta) and its inside carries be
(alpha',beta'). If the observed output digits are l,h and the common
intermediate raw sum is T=s_low+s_high, then

    l=T+alpha-b*alpha',
    h=T+beta'-b*beta.

Thus

    D=h-l+alpha+b*beta=beta'+b*alpha'.

There is at most one possible inside second-carry pair: divide D by b
and require quotient and remainder to be bits. Then

    T=l-alpha+b*alpha',       0 <= T <= 2b-2.          (2)

For the first addition, let its outside carry pair be (a,c) and try each
of the four inside pairs (a',c'). Its input opposite digits have some
sum U. The intermediate digits obey

    s_low=U+a-b*a',
    s_high=U+c'-b*c.

Set Delta=c'+b*a'-a-b*c. The only possible intermediate digits and
original radial sum are

    s_low=(T-Delta)/2,
    s_high=(T+Delta)/2,
    U=s_low-a+b*a'.                                  (3)

Accept the trial if both halves are integers, each intermediate digit
lies in [0,b-1], and U lies in [0,2b-2]. These tests are sufficient:
every such U has a legal original digit split, and shared carries make
all neighboring columns agree. Therefore no global constraint has been
discarded by the paired-column inversion.

For an even source width m, the final first carries must meet (a=c),
as must the second carries (alpha=beta). For an odd source width, let
d be the remaining output center digit. Then

    s_mid=(d-alpha+b*beta)/2,
    c_mid=(s_mid-a+b*c)/2.                            (4)

Both divisions must be integral and both digits must lie in [0,b-1].
The empty source is handled directly: Q(0,0)=(1,1).

## 3. Reading the actual output from its outside inward

The low m-digit block is offset by one digit from the full target's
radial center. A pending low digit accounts for this exactly. An
interior state is

    (alpha,beta,a,c,pending).

The first radial pair, of sum p, chooses the highest target digit
t in {0,1}, and the other digit must be p-t in [0,b-1]. It initializes

    (1,t,0,0,p-t).                                   (5)

For each later target pair of sum p, choose its legal low digit l and
high digit h=p-l. Apply Section 2 to the pair (pending,h), retain each
legal inside carry quadruple, and store l as the new pending digit.
There are at most 16b interior states before determinization.

If the full target has even width, the pending digit is the odd source
block's center; apply (4). If the full target has odd width and a
central digit d remains, first process (pending,d), then require both
carry pairs to meet. A full target of width one accepts only its center
digit one. Width zero has no Q predecessor.

Each branch chooses precisely the literal target digit splits and the
first-addition carries. Section 2 reconstructs all needed input sums.
Hence acceptance is equivalent to existence of a literal Q predecessor,
not merely a necessary path condition.

## 4. The exact four-state padding calculation in base nineteen

Starting before the first target pair, reading S=(16,23,9) gives:

| Prefix read | Complete reachable state set |
| --- | --- |
| 16 | (1,0,0,0,16); (1,1,0,0,15) |
| 16,23 | (0,0,0,1,8); (0,1,0,1,7); (1,0,0,1,9); (1,1,0,1,8) |
| 16,23,9 | (0,0,1,0,1); (0,1,1,0,0); (1,0,1,0,2); (1,1,1,0,1) |

Call the last set F. Starting instead from F, the next S gives:

| Next symbols read | Complete reachable state set |
| --- | --- |
| 16 | (0,0,0,0,15); (0,1,0,0,14); (1,0,0,0,16); (1,1,0,0,15) |
| 16,23 | (0,0,0,1,8); (0,1,0,1,7); (1,0,0,1,9); (1,1,0,1,8) |
| 16,23,9 | F |

These are finite local equations with every digit split and every carry
bit included. The equality F --S--> F proves (1) by induction on k;
it is not an extrapolation from a bounded center search. F rejects an
empty residual center and accepts a one-digit center exactly when it
is one.

The residual language is recognized by a complete deterministic graph
with 793 reachable subset states over the 37-symbol alphabet 0..36.
The graph retains separate even-width acceptance and the full set of
accepted odd central digits. Its finite-state derivation applies at
every residual width; the count table below is obtained by exact path
counting on that graph.

| Residual width | All radial centers | Image-eligible centers |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 19 | 1 |
| 2 | 37 | 10 |
| 3 | 703 | 10 |
| 4 | 1,369 | 200 |
| 5 | 26,011 | 199 |
| 6 | 50,653 | 4,079 |
| 7 | 962,407 | 4,114 |
| 8 | 1,874,161 | 84,179 |
| 9 | 35,609,059 | 84,817 |
| 10 | 69,343,957 | 1,737,065 |
| 11 | 1,317,535,183 | 1,748,665 |
| 12 | 2,565,726,409 | 35,844,986 |

For example, the width-nine residual image language contains 84,817 of
the 35,609,059 radial centers. This remains an exact image count. Its
earlier use as a filter for wider growth-cycle searches has been
superseded by the all-width obstruction above; no such S-growth cycle
exists inside or outside this language.

Among the already recorded six-map growth sources, this necessary
language retains zero of eight at width six, one of 64 at width seven,
and eight of 124 at width eight. It contains every recorded growth
target, as it must. These observations are finite image controls. The
universal cycle exclusion comes from the separate temporal stripping
proof, rather than from these counts or from the DFA alone.

## 5. A simpler universal residue filter

In base nineteen, modulo 360, reversal preserves values at odd retained
width and multiplies them by 19 at even retained width. Hence

    Q(c,m) = 4c+1 mod360       if m is odd,
    Q(c,m) = 40c+1 mod360      if m is even.

Every odd-width Q image is therefore 1 modulo 40 after just one map.
This strengthens the interpretation of the earlier growth-target
filter: it is already a one-image restriction. For odd-width centers,
S padding is c -> 19c+102 modulo360, and it preserves and reflects the
class 1 modulo40. Thus every odd-width center in the residual image
language above is 1 modulo40.

After at least two Q steps, every even-width output is 5 modulo40,
because its preceding odd-width output is 1 modulo40. The even-width
radial description does not determine the value modulo40 independently
of its digit splits, so this literal-output condition is not a valid
mod40 test on canonical even-width radial representatives.

## 6. A genuinely infinite auxiliary orbit in base four

For m>=0 define

    x_m=(4^m-1)/3.

Its retained-width word consists of m ones. Reversal fixes x_m, and the
first sum is the m-digit all-twos word 2x_m<4^m. Therefore

    Q(x_m,m)=(4x_m+1,m+1)=(x_(m+1),m+1).             (6)

This proves infinite continuation from the nonempty finite seed (1,1).
Its even-width radial words are repetitions of the single pair sum 2;
its odd-width radial words have the same pairs and central digit one.
This also supplies a direct positive control for a growth-return tool:
Q^2 of the empty center adds one stationary pair (2).

All these auxiliary values are palindromic. Q differs from ordinary
reverse-and-add and from the compressed map P. Formula (6) alone does
not prove an ordinary nonpalindromic trajectory; an actual exterior
embedding would need its own proof.

## 7. Reproduction and verification limits

Implementation: [auxiliary_image_restrictions.py](../lychrelf/auxiliary_image_restrictions.py).
The `residual_dfa` function constructs the complete graph, and
`accepted_radial_codes` generates only eligible radial centers while
pruning prefixes with no accepted completion. The generator preserves
the earlier image-filtered search capability and can support further
image-language analysis. The universal S-growth obstruction removes
the need for further cycle searches in this architecture. The
generator's restriction remains unsuitable for complete edge-inventory
claims.

Run:

```sh
python3 scripts/probe_auxiliary_image_restrictions.py
python3 scripts/certify_quaternary_auxiliary_obstruction.py
python3 scripts/validate_auxiliary_image_restrictions.py
python3 -m unittest tests.test_auxiliary_image_restrictions
```

The probe independently computes literal Q images for bases 2,3,4,5,19
through target width five and compares every possible radial target
against the recognizer. It checks the four-state stationarity table,
counts every graph path through width 33, checks all recorded growth
edges against the image language, and verifies the base-four all-ones
identity on finite controls. The universal claims are proved in
Sections 2--6; finite controls serve to detect implementation errors.
No solver UNSAT claim is used, and no ordinary Lychrel existence or
universal Q termination is claimed.

The independent validator reconstructs the local inverse table by enumerating
first-addition raw sums, rather than using the producer's half-difference
formula. It rebuilds all 29,341 transitions of the 793-state graph and
checks every target and accepting center. Its literal controls enumerate
all source digit words, independently of the producer's radial representatives.
The separate [embedding obstruction](quaternary-auxiliary-embedding-obstruction.md)
explains why the base-four all-ones orbit cannot be transferred into P
by a periodic finite head around its complemented all-twos center.
