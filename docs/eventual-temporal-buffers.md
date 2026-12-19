# Two-phase buffers with a finite head and a periodic tail

## 1. Results and scope

The compressed last-digit-one plateau has arbitrarily long finite
continuations in bases **19,24,25,26,29,35**. Four of these bases are odd.
Thus the bounded plateau arguments proved for bases three and five do
not extend to every odd base.

In each new base two eventually periodic radial rays alternate under the
map. A finite initial head is essential: the recurring interior carry
states need not be reachable from an actual exterior root without it.
All legal digit splits and all finite centers are allowed, including
empty centers and both width parities. The first temporal phase is
arbitrary. The one-step losses are:

| Base | Head pairs | Tail period | Loss from phase 0 | Loss from phase 1 | Guaranteed duration |
| ---: | ---: | ---: | ---: | ---: | --- |
| 19 | 17 | 3 | 1 | 2 | 3r pairs give 2r maps |
| 24 | 3 | 8 | 1 | 1 | K pairs give K maps |
| 25 | 13 | 7 | 2 | 1 | 3r pairs give 2r maps |
| 26 | 3 | 11 | 1 | 1 | K pairs give K maps |
| 29 | 7 | 6 | 2 | 2 | 4r pairs give 2r maps |
| 35 | 3 | 36 | 2 | 2 | 4r pairs give 2r maps |

The frozen [stationary-ray graphs](stationary-plateau-buffers.md) exclude
temporal period one in all six bases. Hence two is the smallest possible
temporal period in this ray architecture. It is not the period of a
finite integer: the width increases at every step and the guaranteed
prefix becomes shorter.

No member of an infinite family of finite buffers is thereby proved to
survive forever. No ordinary Lychrel existence or general core-termination
claim is made. The new odd-base examples concern this partial core map,
not ordinary palindrome avoidance.

## 2. Fixed-width map and eventual radial patterns

For a word V at retained width m and base b, define

```text
H=V+R_m(V)+1,
P_b(V)=H+R_m(H), stored at width m+1, provided H<b^m.
```

See [the core interpretation](one-digit-plateaus.md). Leading zeros are
part of the representation. Radial sums s_i are sums of disjoint opposite
digits, starting at the exterior. A middle digit of an odd-width word is
not one of these pairs.

An eventual ray is specified by a head A_j of length a and a nonempty
tail word B_j of length l. Its symbols are those of `A_j B_j B_j ...`.
The two phases j=0,1 use the same a and l. The full arrays in Appendix A
are stored as `A_j` followed by one copy of `B_j`.

For example, the base-nineteen rays have heads

```text
A0=16,27,27,19,21,27,15,13,22,21,12,11,8,12,23,13,36
A1=16,33,35,20,8,23,30,22,16,12,12,11,20,23,15,18,27
```

and share `B0=B1=(20,13,27)`. The head changes every step even though
the interior tail is stationary. Dropping the head would discard the
actual-root condition that made the construction possible.

Let C_j(K) denote finite words whose first K disjoint pair sums agree
with the phase-j ray. Every such prefix is realizable: split each sum s
as low digit min(s,b-1) and high digit max(0,s-b+1), then insert any
finite center. Other legal splits have the same pair sums.

Every first ray symbol in Appendix A is at most b-2. The high column of
H therefore remains below b even if it receives an inward carry one.
Thus P_b exists for every member of C_j(K) whenever K>=1, independently
of any finite-center compatibility in a formal carry graph.

## 3. Exact necessary carry graph with a nonrepeating head

Use the frozen five-coordinate state `(c,d,e,f,k)`: low and high carries
of the first addition, low and high carries of the second addition, and
its pending high digit. Both actual roots are retained:

```text
(1,0,0,0,0), (1,0,0,1,1).
```

For input radial sum s and inward high bits d',f', solve

```text
c',u=divmod(s+c,b),  v=s+d'-b*d,
e',z=divmod(u+v+e,b),  h=u+v+f'-b*f.
```

Require u,v,z,h to be legal digits, emit z+k, and continue at
`(c',d',e',f',h)`. The pending digit accounts for the extra output width.
The independent validator instead enumerates all four next carry bits
and solves the four digit equations, so graph construction and checking
do not share new producer arithmetic.

Augment the carry state by a position in `0,...,a+l-1`. Advance the
position normally until its last value, then return to a, not to zero.
This preserves the finite head exactly. At phase j the input is its
specified symbol and the expected output is the phase-(1-j) symbol at
the same radial depth. Enumerate every reachable edge; retain wrong
outputs rather than treating the desired ray as an imposed output.

For each wrong edge, collect every vertex reachable after that edge.
The certificate gives an exact longest-path rank on this entire set:

```text
rank(q)=max({0} union {1+rank(z): q -> z}).
```

Every edge strictly lowers the rank. Let M_j be the largest rank at a
wrong-edge target. The complete reconstruction checks every edge,
reachability from both roots, coverage of the entire wrong-output cone,
and every rank equality. In all twelve graphs, `M_j+1` is the loss L_j
in the result table.

If a finite map reads K input pairs and gives a wrong output at depth i,
then its path must read K-i-1 additional pairs. This is at most M_j, so
`i>=K-L_j`. Therefore

```text
V in C_j(K) => P_b(V) defined and in C_(1-j)(max(0,K-L_j)).
```

This is a restriction on actual finite maps, which already exist by the
outer-sum bound. It does not infer a finite center from a relaxed path.
An input of width at least 2K has output width at least 2K+1; every
retained output pair is disjoint, including for an empty initial center.

## 4. Arbitrarily long actual finite continuations

As long as the protected pair count is positive, another map exists.
For losses L0,L1 and initial phase j, write

```text
K-1=(L0+L1)*q+t, 0<=t<L0+L1.
```

The exact count guaranteed by this loss accounting is
`2q+1+[t>=L_j]`. The final one counts a defined map even if its output
has no protected pair remaining. These formulas yield the result table
for every positive parameter; finite numerical lifetimes are not used
in this induction.

This also defeats a uniform duration bound after any fixed required
history depth h: start with a buffer guaranteeing h+T maps and take its
state after h maps. That state has h actual plateau predecessors and
at least T further maps. Increasing T changes the initial finite word.

## 5. Complete two-phase census in bases three through thirty-six

Compose two copies of the exact relation at each radial depth. Start
from all four pairs of actual roots. An edge feeds a sum through the
first copy and then the second, retaining it when the final sum equals
the initial one. Every possible intermediate sum and inward carry choice
is included. An infinite two-phase radial ray would induce an infinite
path in this necessary graph, even if its radial symbols were not
periodic.

The complete graphs have cyclic vertices exactly in bases

```text
4,10,12,16,18,19,22,24,25,26,28,29,34,35.
```

The other graphs are acyclic, excluding a two-phase radial ray in this
architecture for those bases. The eight previously stationary-positive
bases are included, as they must be. This census is not an exclusion of
three-phase or more general changing rays; base six is already a
[counterexample to that inference](temporal-plateau-buffers.md).

All 34 graphs finish below the unchanged 100000-state cap. A cap is never
interpreted as emptiness. The positive buffer proofs depend on their
complete unrestricted-output graphs, not only on the existence of a
cycle in these necessary composition graphs.

## 6. Discovery, canonicalization, and finite lifetime controls

A shortest reachable path to a recurrent vertex supplied a finite head;
a return path supplied its repeated tail. The path was chosen with
both first phase symbols at most b-2. The joint pair of phase words was
then reduced to a primitive tail, and matching symbols were removed
from the end of the head while rotating that tail. This changes its
representation, not the infinite ray. It is not a proof of globally
shortest head or tail among every possible construction.

A scan of shortest path/cycle candidates found robust patterns in all
six new bases. The selected patterns were subsequently checked using
the complete phase relation. For phase-zero canonical realizations with
a central zero, the exact finite lifetimes are:

| Base | One tail copy | Two copies | Four copies | Eight copies |
| ---: | ---: | ---: | ---: | ---: |
| 19 | 91 | 117 | 165 | 309 |
| 24 | 113 | 211 | 341 | 628 |
| 25 | 130 | 216 | 281 | 464 |
| 26 | 95 | 234 | 321 | 665 |
| 29 | 85 | 112 | 206 | 314 |
| 35 | 334 | 476 | 857 | 1535 |

These seeds contain the complete head plus the stated number of tail
copies. Literal integer reversal independently replays each full
trajectory and verifies its next overflow. No lifetime fit is used.
One-step controls cover cuts before, at, and after the head/tail boundary,
three different digit splits, every one-digit center, an empty center,
and boundary two-digit centers. Longer controls replay the entire
guaranteed duration. The graph proof supplies the unrestricted center
quantifier; these controls test implementation and width handling.

## 7. A necessary period restriction for a growing base-nineteen center

A natural next attempt is a return with the same phase head and the
same finite radial center, inserting q additional copies of the common
tail. Each copy adds six physical digits, and each map adds one digit,
so such a return would take exactly 6q maps. Its total digit sum would
increase by `q*(20+13+27)=60q`, independent of digit splits.

At base nineteen, reversal preserves residue modulo eighteen. Every
successful map therefore satisfies

```text
P(V) = 4V+2 modulo 18.
```

Six maps act as `V -> 10V+12 modulo18`. Iteration gives

```text
P^(6q)(V)-V = 9V+12q modulo18, q>=1.
```

For completeness, after the first six-map block the source is even.
Multiplying the previous congruence by ten and adding twelve keeps its
coefficient ten modulo eighteen and adds another twelve to the constant;
this proves the displayed formula by induction for every q.

Equating the increase to 60q gives `9V+6q=0 modulo18`. The term 9V is
zero or nine, whereas 6q is zero, six, or twelve. Thus V must be even
and q must be divisible by three. Such a growing return, if it exists,
has period divisible by **18**. The condition is necessary only: it
neither constructs a return nor excludes longer ones or changing centers.

The independent modular check verifies the six-map affine identity and
its complete residue transition table. The all-q induction above, rather
than a finite sample of q, supplies the unbounded conclusion.

A separate finite-center search at exactly two input tail copies tested
all 78793 radial centers of widths zero through six. It found no
six-map growth transitions through width five. At width six there are
eight: the input triples have first sum in {20,29}, second in {4,13},
third in {27,36}; all map to the center triple (26,12,19). None preserves
its center. These are finite controls at one tail count, not a proof
about arbitrary center width or repeated growth steps at changing tail
counts. In particular, lack of a cycle in this fixed-count query is not
an all-count termination theorem.

The producer exhausts these centers using the exact radial update. The
independent validator constructs a literal integer for every center,
performs six retained-width integer maps, extracts the resulting pair
sums, and compares the complete transition list. An odd-width center's
last radial entry is twice its middle digit, giving 19 choices rather
than 37. The width counts are 1,19,37,703,1369,26011,50653. Arbitrary
splits with the same sums have the same first incremented sum, so one
realization covers each radial center. Both algorithms and the eight
transitions are included in the package, not left as a temporary search.

## 8. Reproduction and preservation

```sh
python3 scripts/certify_eventual_temporal_buffers.py
python3 scripts/validate_eventual_temporal_buffers.py
python3 -m unittest discover -s tests -p test_eventual_temporal_buffers.py -v
```

The source-bound certificate and independent report are
[certificate](../results/eventual_temporal_buffers_certificate.json.gz) and
[validation](../results/eventual_temporal_buffers_validation.json).
The [implementation](../lychrelf/eventual_temporal_buffers.py) contains the
exact arrays and a closed guaranteed-duration calculator. Mutation tests
reject missing composed or incorrect-output edges, wrong continuation
ranks, insufficient losses, removal of the head, and unsupported infinite
or sufficiency claims.

All 1068 non-overview bindings of the frozen radial checkpoint are
preserved. Its manifest SHA-256 is
`1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c`.
Only new files are introduced by this package. Repository integration,
full regression, and final byte freezing are performed separately.

## Appendix A. Exact two-phase arrays

For each array the first a entries form the head; the remaining l entries
repeat forever. These numbers are pair sums, not individual base digits.

### Base 19

Head length a=17, tail length l=3.

```text
phase 0: 16,27,27,19,21,27,15,13,22,21,12,11,8,12,23,13,36,20,13,27
phase 1: 16,33,35,20,8,23,30,22,16,12,12,11,20,23,15,18,27,20,13,27
```

### Base 24

Head length a=3, tail length l=8.

```text
phase 0: 21,34,35,38,36,30,18,26,37,21,24
phase 1: 21,42,22,8,10,16,28,20,9,25,22
```

### Base 25

Head length a=13, tail length l=7.

```text
phase 0: 22,28,17,13,6,14,26,41,17,27,10,17,36,42,33,24,28,22,23,36
phase 1: 22,28,17,13,14,17,8,12,21,16,25,32,34,35,30,18,7,28,44,46
```

### Base 26

Head length a=3, tail length l=11.

```text
phase 0: 7,21,26,20,12,16,24,31,28,10,19,19,15,26
phase 1: 15,33,18,16,40,31,31,35,16,26,34,26,19,6
```

### Base 29

Head length a=7, tail length l=6.

```text
phase 0: 26,41,16,14,33,34,34,32,28,32,36,48,48
phase 1: 26,50,29,6,10,21,24,20,8,8,24,28,24
```

### Base 35

Head length a=3, tail length l=36.

```text
phase 0: 10,17,9,32,61,56,53,56,52,36,39,30,4,27,47,33,30,45,56,63,52,49,50,29,14,14,12,6,13,36,35,29,45,57,60,48,31,34,26
phase 1: 21,55,52,49,50,29,14,14,12,6,13,36,35,29,45,57,60,48,31,34,26,32,61,56,53,56,52,36,39,30,4,27,47,33,30,45,56,63,52
```
