# No periodic finite head embeds the quaternary all-twos auxiliary center

## 1. The proposed embedding and its complete obstruction

The auxiliary base-four map Q has the infinite all-ones orbit
x_m=(4^m-1)/3. Digit complement gives the all-twos center
r_m=2(4^m-1)/3 for the partial center map

    G(r,m)=2*4^m+h+R_m(h),
    h=r+R_m(r)+1-4^m >= 0.

For every m>=1, h=(4^m-1)/3, so G(r_m,m)=r_(m+1).
It is natural to seek finitely many outer heads A_0,...,A_(p-1) such that

    P(A_j[r_m])=A_(j+1 mod p)[r_(m+1)]                (1)

at every width m, or from some width onward. This would embed an actual
infinite center orbit into the compressed map P.

**Obstruction theorem.** No finite heads satisfy (1), for any positive
finite period p and any finite head length. The proof is uniform in both
parameters. More generally, every temporally periodic necessary radial
ray for base-four P is already stationary at each radial position.
The proof below is a finite carry calculation with an induction on
radial depth, not an extrapolation from bounded period searches.

This excludes this specific all-twos-center architecture. It does not
exclude aperiodic outer behavior, moving head lengths, a different
auxiliary orbit, or ordinary Lychrel numbers in base four.

## 2. Local carry relation

For P, a radial state is q=(c,d,e,f,k): the two first-addition carries,
the two second-addition carries, and a pending high output digit.
All four carries are bits; k is a base-four digit. On an input opposite
sum s in 0..6, choose inside high carries d',f' in {0,1} and compute

    4*c'+u=s+c,
    v=s+d'-4*d,
    4*e'+a=u+v+e,
    z=u+v+f'-4*f.

Require 0<=u,v,a,z<=3. The output opposite sum is a+k and the inside
state is (c',d',e',f',z). The two possible P exterior roots are

    R0=(1,0,0,0,0),       R1=(1,0,0,1,1).

A temporal p-cycle at a fixed radial depth consists of states q_j and
symbols s_j with a valid local edge q_j --s_j/s_(j+1)--> q'_j for every
j modulo p. Thus the phase symbols form a closed walk in the local
input/output symbol graph permitted by the current state class.

## 3. Five complete state classes

Define these five classes:

| Class | States |
| --- | --- |
| R | R0=(1,0,0,0,0), R1=(1,0,0,1,1) |
| T | (1,0,0,0,3) |
| B | B0=(0,1,1,0,0), B1=(0,1,1,1,1) |
| E | E0=(0,0,1,0,1), E1=(0,0,1,1,2) |
| F | (0,1,1,0,3) |

For a class X, let H_X contain a directed symbol edge s->t whenever
some q in X has a legal carry edge consuming s and emitting t. Direct
substitution in Section 2 gives the complete symbol relations:

| Class | Complete symbol relation |
| --- | --- |
| R | 0->{1,2}; 1->{1,3,4}; 2->{2,3}; 3->{3,4} |
| T | 0->{4,5}; 1->{6}; 3->{6} |
| B | 3->{0,1}; 4->{1,2}; 5->{0,1,3}; 6->{2,3} |
| E | 0->{2,3}; 1->{1,2,4}; 2->{3,4}; 3->{5} |
| F | 3->{3}; 4->{4,5}; 5->{3,6} |

Every closed walk in any of these graphs is a repetition of a single
self-loop. R permits only 1,2,3; E permits only 1; F permits only 3,4.
T and B have no closed walks. In particular no local temporal cycle
can change its symbol between phases.

Retaining the carry states of each self-loop gives the complete
cyclic transition table:

| Current class | Uniform symbol | Required state in every phase | Possible next states |
| --- | ---: | --- | --- |
| R | 1 | R1 | B0 or B1 independently per phase |
| R | 2 | R1 | E0 or E1 independently per phase |
| R | 3 | R0 | T |
| E | 1 | E0 | F |
| F | 3 | F | F |
| F | 4 | F | R0 or R1 independently per phase |

There are no other cyclic local choices. Starting from the P roots,
all phase states are in R. The table shows inductively that all phase
states at the next depth lie in one common class from this same list.
At each depth the symbol is uniform across all phases. This proves the
claimed collapse of every finite temporal period to a stationary
radial word, without placing any bound on that period.

## 4. Why the all-twos center cannot occur

To preserve the all-twos center for arbitrarily large m, its interior
opposite sums are all four. After enough such pairs are read, the first
addition has both carries one: 2+2+1=5 gives the all-ones intermediate
center and carry one. The second addition has both carries zero:
1+1=2 gives the all-twos output center with no carry. Its pending
high digit is two. Thus the necessary deep interior state is

    D=(1,1,0,0,2),      D --4/4--> D.                 (2)

State D is absent from every class in Section 3. Equivalently, the
cyclic table has no path ending in a permanently repeated symbol four:
F --4--> R, and R does not admit a cyclic self-loop on symbol four.
A finite head followed by sufficiently many all-four radial pairs
therefore contradicts the table. This proves the obstruction even if
(1) is required only above some finite starting width.

For the one-phase case alone, there is also a concise modular view.
The known stationary coordinate is

    w=k+7c+d-f-5 mod15.

The live P root R1 has w=2 and the infinite-continuation orbit
2 -> 11 -> 8 -> 14 -> 2, with an optional critical self-loop at 14.
The desired D has w=5. It is unreachable. This shorter argument only
handles one phase; Section 3 supplies the unrestricted-period result.

## 5. Verification and limits

The producer in
[certify_quaternary_auxiliary_obstruction.py](../scripts/certify_quaternary_auxiliary_obstruction.py)
rebuilds every local edge directly from the column equations, checks
all seven-symbol graph closures, and saves the complete edge tables.
It also checks the existing temporal-graph implementation at periods
one through eight. Those controls have respectively 3*2^p+2 states
and 3*2^p+3 edges, and never reach D in every phase. They validate the
implementation but are not the proof for arbitrary p.

The exact Q orbit and this failed embedding attempt should both be
retained. The auxiliary construction supplies actual infinite finite
survival, whereas the finite-head route from it to P is obstructed for
all finite temporal periods. Neither result settles the original
ordinary reverse-and-add existence question.

The [independent validator](../scripts/validate_auxiliary_image_restrictions.py)
uses quotient-and-remainder column arithmetic to reconstruct the producer's
bit-enumerated relation. It checks the five complete local classes,
all symbol-graph closures, and the cyclic class transition table.
Run `python3 scripts/validate_auxiliary_image_restrictions.py` after both
image and obstruction producers. The focused tests deliberately corrupt
local edges, deterministic transitions, counts, and claimed scope.
