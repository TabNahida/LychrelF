# Periodic interior carries and the two-digit collapse theorem

**English** · [简体中文](periodic-bulk-dynamics.zh-CN.md) · [Topic index](topics.md)

## 1. Results and scope

**In every integer base, a reverse-and-add return with positive length
growth whose two outermost growing interiors both have periods dividing
two must have constant digits in both interiors at every recurring phase.**
The statement allows arbitrary fixed finite boundaries and intervening
fixed words. With more than two
growing regions it restricts only the outermost paired regions.

The local reason is stronger: in the exact necessary bulk graph, an
overflow followed by one more step sends every period-two state into
the absorbing set of constant interiors. This explains why increasing
the previous search from single digits to two-digit words produced
predecessors of constant-run mechanisms rather than a new periodic
interior mechanism.

The theorem does not extend to word width three. Complete necessary
bulk graphs have positive-growth nonconstant cycles in bases two through
seven. Their finite boundaries remain unsolved. An endpoint-filtered
search of 9,852 three-digit templates finds no full symbolic return
within 32 transitions. This is a bounded search, not a nonexistence
result for three-digit words or for any of these bases.

## 2. Radial coordinates and the periodic carry equations

Index digits by radial depth i from the respective outside ends. In
two long paired periodic interiors, let l_i be the low-side digit and
h_i the high-side digit, with common period r. Different initial
periods may be replaced by their least common multiple. The raw column
sum is s_i=l_i+h_i; it has the same value at the two reflected positions.

Write c_i for the carry entering low-side column i from smaller radial
depth. Its output and outgoing carry satisfy

```math
u_i=s_i+c_i-bc_{i+1},\qquad
c_{i+1}=\lfloor(s_i+c_i)/b\rfloor. \qquad\text{(1)}
```

On the high side, carries run in the opposite radial direction. Write
d_i for the carry leaving column i toward the outer end. Then

```math
v_i=s_i+d_{i+1}-bd_i,\qquad
d_i=\lfloor(s_i+d_{i+1})/b\rfloor. \qquad\text{(2)}
```

All carries are bits. In the deep periodic interior their indices are
taken modulo r. The successor low word is u_i. If the complete numeral
has length increase delta in {0,1}, its high word is

```math
h'_i=v_{i-\delta}. \qquad\text{(3)}
```

An overflow inserts a new outer digit, so every old high-side output
moves inward by one radial position. This is why only the high word
rotates. Treating overflow as no rotation would lose this theorem.

### 2.1 Why periodic carries are necessary inside long finite words

For a raw sum s the carry map f_s(c)=floor((s+c)/b) is constant zero
when s<=b-2, the identity when s=b-1, and constant one when s>=b.
A composition over one full period is therefore either constant or
the identity. In the constant case its first complete period fixes
the carry for all subsequent copies. In the identity case every bit
is already periodic. The same argument works from the opposite end.

Thus, away from the finite boundaries by one complete period, actual
carry patterns in arbitrarily long periodic regions satisfy (1)--(2).
An extra position is retained when applying the overflow shift (3).
The graph permits the two periodic carry choices independently and
permits either global overflow; it can admit unrealizable boundaries,
but it loses no actual family.

Every fixed-boundary returning family with these paired growing
interiors consequently supplies a closed walk in this finite graph.
Choose one sufficiently long parameter value for all of its finitely
many phases. The sum of its overflow labels is the actual total digit
growth, which is positive for a growing return.

## 3. Two-digit words have equal unshifted outputs

Set r=2. If s_0=s_1=b-1, each side independently chooses a constant
carry zero or one. Its entire output word is respectively (b-1,b-1)
or (0,0). Both output interiors are already constant.

Otherwise the one-period carry map is constant, so there is a unique
periodic carry solution in each direction. Given the low-side solution,
define d_i=c_{i+1}, with indices modulo two. This satisfies (2), because

```math
d_i=c_{i+1}=f_{s_i}(c_i)=f_{s_i}(d_{i+1}). \qquad\text{(4)}
```

Uniqueness makes it the high-side solution. Substitution gives

```math
v_i=s_i+c_i-bc_{i+1}=u_i. \qquad\text{(5)}
```

Every successor therefore has either constant interiors or words
(u,u) without overflow and (u,swap(u)) with overflow.

If u=(a,c), a swapped pair has constant raw sum a+c at both positions.
For any constant raw sum, periodic carries produce constant output
words: the carry is uniquely constant unless the sum is b-1, when
each of the two constant carry choices still gives a constant word.

**Absorption lemma.** Every overflow edge at word width two is followed
only by edges whose target has two constant interiors. Once both sides
are constant they remain constant under every later bulk transition.

This also handles initially unequal or nonconstant words; no symmetry
of the input was assumed. The case of period one is included as a
constant word of width two.

## 4. Positive-growth returns and complete recurrent classification

A positive-growth closed walk contains an overflow. The absorption
lemma puts it in the constant set after at most one further step.
Since that set is absorbing and the walk closes, every state on that
walk must already be constant. This proves the theorem in Section 1
without a base bound, boundary-width bound, or temporal-period bound.

It is also possible to classify all recurrent states, including those
with zero growth. Any nonconstant recurrent state must have equal
words (u,u): a swapped unequal pair goes to constants and cannot recur.
Its recurrent outgoing edge must have zero overflow. Write

```math
x=u_0+bu_1,\qquad M=b^2-1.
```

Summing the two columns of (1) gives

```math
x'=2x-Mc_0,\qquad x'\equiv2x\pmod M. \qquad\text{(6)}
```

For nonextreme recurring values, use 0<x<M. The critical value M/2,
when integral, has equal digits (b-1)/2 and is not a nonconstant word.
Write M=2^nu*m with m odd. Under doubling modulo M, a residue is
periodic exactly when it is divisible by 2^nu: necessity follows from
(2^p-1)x=0 mod M, and sufficiency from invertibility of two modulo m.

The complete recurrent-state set is therefore:

- the four ordered pairs of constant extreme words (0,0) and (b-1,b-1);
- the equal-word states (u,u) with x=j*2^nu for 1<=j<m.

The four extreme pairs all have self-loops; mixed pairs may also switch
to each other. The nonextreme diagonal states follow the doubling
permutation. These observations prove sufficiency of the entire list.

If oddpart(n) denotes the largest odd divisor, the total recurrent-state
count is

```math
\boxed{\mathrm{oddpart}(b^2-1)+3.} \qquad\text{(7)}
```

The nonconstant states number

```math
\mathrm{oddpart}(b^2-1)-\mathrm{oddpart}(b-1), \qquad\text{(8)}
```

because the constant nonextreme digit cycles are precisely the nonzero
periodic residues for doubling modulo b-1. Every edge within a
nonconstant recurrent component has zero overflow. For even bases,
(8) simplifies to b(b-1). The presence of these zero-growth cycles
does not yield reverse-and-add numeric cycles: the ignored boundaries
would still have to close, and positive integers strictly increase.

## 5. Three-digit words evade this obstruction

With r=3, setting d_i=c_{i+1} no longer gives (4), since c_{i+2} need
not equal c_i. Independent directional carry patterns can give
different nonconstant output words. This is the precise step at which
the period-two argument fails.

For example, in base four the following radial states form a valid
necessary bulk cycle. Both words are listed in radial order, rather
than as conventional numeral values:

| Low word | High word | Overflow on the outgoing edge |
| --- | --- | ---: |
| 001 | 001 | 1 |
| 002 | 200 | 1 |
| 202 | 220 | 1 |
| 032 | 302 | 0 |

The last edge returns to the first state. It has length growth three,
so repeating it twice has growth six, compatible with the total
length increment of two growing three-digit blocks. This is only a
bulk consistency example; no finite prefix, middle, or suffix is
asserted to realize it.

Complete width-three bulk graphs in bases 2,3,4,5,6,7 have respectively
34,64,366,190,1370,876 recurrent states. Each has a positive-growth
nonconstant cycle, saved with every carry and overflow label.

### 5.1 Synchronizing the true outer endpoints

The bulk graph's overflow bit must agree with that of the complete
numeral. Form its product with the existing leading/trailing endpoint
graph, joining only edges with the same overflow. Remove edges between
distinct strongly connected components. Every returning full family
survives this necessary synchronization, although interior-to-boundary
carry matching is still unsolved.

The product has 50,134,1122,464,7138,3870 recurrent states in the six
bases above. It provides a smaller, structurally chosen template set
for exact polynomial exploration.

## 6. The three-digit experiment and its limits

The search uses templates

```math
u\,U^k\,v\,V^k\,z,
```

with u in {1,b-1}, z in {0,1}, v in the distinct set {0,1,b-2,b-1},
and U,V each exactly three digits, retaining leading zeros. Only
nonconstant recurring joint endpoint/bulk states are selected. With
one fixed digit at each end, radial words (l,h) determine

```math
U=(h_1,h_2,h_0),\qquad V=(l_0,l_2,l_1). \qquad\text{(9)}
```

This alignment is checked against literal concatenation. The
[periodic polynomial engine](periodic-polynomial-orbits.md) derives
every reversal exactly, keeping a single common parameter domain.

| Base | Distinct templates | Identically palindromic phase | Unclosed after 32 steps |
| ---: | ---: | ---: | ---: |
| 2 | 84 | 22 | 62 |
| 3 | 216 | 98 | 118 |
| 4 | 1,512 | 405 | 1,107 |
| 5 | 432 | 237 | 195 |
| 6 | 5,352 | 1,659 | 3,693 |
| 7 | 2,256 | 877 | 1,379 |
| **Total** | **9,852** | **3,298** | **6,554** |

No full scaled return certifies. There are 218,199 independent scalar
phase-reversal checks at the reported common domain bounds, and 9,852
literal input-word checks. The experiment retains every input and
outcome in [its artifact](../results/three_digit_interior_probe.json).

Rejecting a nonrecurrent starting bulk state only excludes recurrence
there. It does not exclude a transient input that later enters another
bulk cycle. Accordingly this filter is a way to target recurrent
structures, not a complete test of whether every omitted seed is Lychrel.
The fixed one-digit boundaries, finite step limit, and growing common
parameter bounds are additional limitations. No arbitrary-width
three-digit family exclusion follows from these negatives.

## 7. Verification and reproduction

The [implementation](../lychrelf/periodic_bulk.py) enumerates periodic
carry fixed points. Complete graphs at word width two in bases 2--16
agree with the unrestricted theorem, covering 243,847 states. The
[graph artifact](../results/periodic_bulk_analysis.json) stores these
comparisons and all retained width-three states and edges in bases 2--7.

An [independent validator](../scripts/validate_periodic_bulk.py) enumerates
all cyclic carry-bit words directly from column equations and uses
iterative Tarjan components rather than the generator's two-pass
component algorithm. It regenerates the complete graphs, independently
reconstructs the synchronized endpoints, and verifies the exact selected
template set and every saved positive bulk cycle. Its report is
[periodic_bulk_validation.json](../results/periodic_bulk_validation.json).
The audit covers 43,769 complete cyclic sum words, 243,847 two-digit
states and 496,664 edges, all six three-digit graphs, and the exact
9,852 selected templates.

A separate [mathematical review](periodic-bulk-review.md) checks the
all-base recurrence classification, finite-family margins, endpoint
synchronization, and word alignment. It also compares 1,424 labelled
transitions and 2,102 post-overflow successor edges on 598 selected
states, including bases 1286 and 1,000,003, and verifies 335 recurrent
residue successors. It finds no gap under the explicit period-dividing-two
hypothesis on both outer interiors.

Tests compare the graph with literal integer reverse-and-add on long
finite words, verify overflow absorption exhaustively in small bases,
check the all-base recurrent formula, retain a genuine width-three
bulk counterexample, and refuse a graph exceeding its declared state
cap. An initial test sampled the first repeated digit immediately
after a four-digit prefix; overflow correctly drew a digit from that
fixed prefix instead of the periodic interior. Moving the check beyond
the boundary and one settling period resolved this test-domain error.
The resulting boundary margin is explicit in Section 2.1.

```bash
python3 scripts/analyze_periodic_bulk.py
python3 scripts/probe_three_digit_interiors.py
python3 scripts/validate_periodic_bulk.py
python3 -m unittest tests.test_periodic_bulk -v
```

The all-base period-two theorem is an algebraic obstruction. The
finite graph calculations and scalar comparisons audit its implementation
and motivate width-three research; they are not infinite-orbit proofs.
