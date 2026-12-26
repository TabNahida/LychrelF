# Four-edge suffix classification and a sharp nonbinary lower bound

**English** · [简体中文](dyadic-four-suffixes.zh-CN.md) · [Topic index](topics.md)

## 1. Statement

Begin at the carry state `00001100` following the boundary
`10001110 -> 00001100` and n additional early loops. For every legal
hierarchy index n and every integer numeral base, the complete list of
accepting suffixes of at most four carry edges is:

| Suffix edges | n | Base | Center | Fixed-width core |
| ---: | ---: | ---: | --- | --- |
| 1 | 0 | 2 | Even | `0001` |
| 2 | 0 | 2 | Odd | `0010001` |
| 4 | 0 | 2 | Even | `0010010001` |
| 4 | 1 | 2 | Odd | `0001001010001` |

There is no accepting zero-edge or three-edge suffix. The first two
rows are the frozen [two-edge classification](dyadic-short-suffixes.md).
The new four-edge words are respectively

```text
00011100,00111101,00101110,00011100
01001100,10011101,00011001,00110110.
```

The leading zeros are part of the fixed-width core architecture.
These words are not claimed to be ordinary Lychrel seeds.

Consequently **a nonbinary accepting suffix in this branch requires at
least five edges**. This bound is sharp: at n=0 the known base-27026
odd-center suffix

```text
01001001,11010010,10110001,00110111,00111111
```

accepts at length five. The witness is rechecked in this package.
There is no numerical base or hierarchy-index cutoff in the lower
bound. The suffix-length scope is explicitly four; no classification
of all longer words or new ordinary Lychrel family follows.

## 2. Why exhaustive coverage can be compressed exactly

The [all-exit theorem](dyadic-exits.md) permits exactly the following
first-edge pattern, before further digit tests:

```text
0 g 0 f 1 e 0 h, with e,g,f,h in {0,1}.
```

Each subsequent carry tuple is initially unrestricted. Odd centers
require equality of the final c pair and d pair. Even centers require
the last c,d pairs to reverse the preceding pairs, and equal final
e and h pairs. These are necessary center conditions. Digit bounds
are postponed, so this is a deliberate overenumeration of legal words.

Every edge has the same linear part A/4, where
`A=[[-3,-2],[2,-4]]`, and its affine translation is linear in the old
and new carry bits. The terminal center functional is also linear in
its carry bits, with row `(-1,4)` for odd centers or `(-7,-2)/4` for
the final even-center edge. Repeated substitution therefore yields

```text
(ap+ct+db+e)/4^k,
```

where `(a,c)` depends only on length k and parity, while `(d,e)` is
an affine function of the independent Boolean carry variables.
No products of carry bits occur: each substitution multiplies the
variable row only by the fixed matrix A. This induction establishes
affineness before any basis evaluation is used.

For k>=2, odd centers have `4+8(k-2)+6=8k-6` independent bits.
The final odd c,d equalities are represented by one bit for each pair.
Even centers have `4+8(k-2)+2=8k-10` independent bits. Their last
c,d pairs are copied in reverse from the preceding tuple rather than
treated as extra free variables. The two remaining bits set the final
e and h pairs. The first-edge fixed bits stay fixed throughout.

Let `(d0,e0)` be the all-zero free-bit offset and let `v_i` be the
change caused by setting only free bit i. Then the exact set of forms,
with multiplicity, is the formal product

```math
X^{d_0}Y^{e_0}\prod_i(1+X^{v_{i,1}}Y^{v_{i,2}}).
```

Negative exponents are allowed; this is a finite Laurent polynomial.
Start with one copy of `(d0,e0)` and replace the count table N at each
bit by `N_new(z)=N(z)+N(z-v_i)`. Induction on the number of bits proves
that every assignment is counted once and only once. Colliding forms
are merged by addition of multiplicities, never discarded.

The complete compression sizes are:

| Edges | Center | Independent bits | Word/parity cases | Distinct forms |
| ---: | --- | ---: | ---: | ---: |
| 3 | Odd | 18 | 262144 | 19772 |
| 3 | Even | 14 | 16384 | 3140 |
| 4 | Odd | 26 | 67108864 | 632988 |
| 4 | Even | 22 | 4194304 | 115076 |

Thus the new classification covers 71,581,696 word/parity cases using
770,976 distinct forms. This is exact aggregation, not sampling.
The certificate records the free-bit groups, baseline, every increment,
all intermediate distinct-form counts, final multiplicities, and an
ordered table digest for each row. The later numeric stage re-enumerates
all feasible carry paths for every remaining base/index pair; equal
center forms are not assumed to have equal digit feasibility.

## 3. A uniform norm bound settles most forms

Write

```math
H=4a^2+2ac+4c^2,\quad J=15d+2a+8c,\quad K=15e-2a-8c.
```

The preserved quadratic norm about the early-loop fixed point gives
the necessary center inequality

```math
(Jb+K)^2/225-(H/15)(8b^2+29b+38)/120\le0.
```

Multiplying by 1800 leaves the integer quadratic

```math
N(b)=(8J^2-8H)b^2+(16JK-29H)b+(8K^2-38H)\le0.\qquad\text{(1)}
```

For every form with positive leading coefficient, the certificate saves
an integer B such that N(B+1)>0 and N'(B+1)>0. The leading coefficient
is positive, so both positivity statements persist for b>B. An integer
center must have b<=B. This is a proved base bound for that form, not
a selected search budget.

For three-edge forms the largest B is 169; for four-edge forms it is
852. In either case the [exact chain theorem](dyadic-chain-acceleration.md)
then supplies every legal base `b=2 modulo 16` and its maximum index

```math
n_{\max}(b)=\left\lfloor\frac{v_2(8b^2+29b+38)-4}{2}\right\rfloor.
```

The largest such index below 852 is three. All bases in the finite
necessary range and their exact limits are saved. The center equation
is then tested exactly, and every candidate must still pass digit
feasibility. No index outside this range can occur in a norm-bounded
form, by the two preceding theorems.

## 4. Finite divisor targets and negative anchors settle the rest

For the forms with nonpositive leading norm coefficient, use the
canonical center numerator pairs C_n,D_n from the short-suffix proof.
Their recurrence is

```math
X_{n+3}=-3X_{n+2}+12X_{n+1}+64X_n.\qquad\text{(2)}
```

Every canonical C_n is odd. The
[all-length nondegeneracy theorem](dyadic-suffix-nondegeneracy.md)
ensures that the constant of its conic is nonzero. Divide the first
three numerator pairs by their positive common gcd g. By (2), this
normalizes the whole nonnegative sequence. The gcd is odd and coprime
to three: the canonical C values cycle through all three residues.

Normalization of the conic is explicit. Substitute `C=g*c,D=g*d` in
the canonical six-coefficient equation; the first three coefficients
acquire g squared, the next two acquire g, and the constant is unchanged.
Then divide all six coefficients by their gcd. At an integer center,
odd c_n divides d_n; reducing this primitive conic modulo c_n proves
that c_n divides its nonzero constant. Removing powers of two leaves
a finite signed odd-divisor target set. The certificate saves g and
the absolute odd constant for every such form; it never silently
uses a canonical constant with differently scaled numerators.

Complete orbits of the three-coordinate recurrence modulo the saved
small moduli remove targets whose residue never appears in a full
orbit. Every retained proof orbit lists all states, verifies no early
repeat, and closes at its initial state. Orbits are shared only when
their modulus and entire initial recurrence state agree.

Every remaining target is an exact value at an integer anchor between
-5 and 6. Negative indices are algebraic auxiliary values obtained by
solving (2) backward; they do not represent negative-length words.
All anchors used here have integer three-coordinate vectors. With

```text
T = [[0,1,0],[0,0,1],[64,12,-3]],
T^3 = I+3B,
B = [[21,4,-1],[-64,9,7],[448,20,-12]],
```

the projected derivative at each anchor is a unit modulo three.
The modulo-three sequence restricts a target to the anchor's residue
class. The binomial lifting lemma gives

```math
v_3(c_{r+3t}-c_r)=1+v_3(t)\qquad(t>0).\qquad\text{(3)}
```

Thus a negative anchor excludes every nonnegative index in that class;
a nonnegative anchor is the only possible occurrence. For indices
before a nonnegative anchor, apply the same lemma at the earlier
index: its derivative is also a unit. Equivalently, the all-integer
index-isometry theorem developed in this continuation supplies the
same uniqueness statement uniformly. The present certificate directly
checks the recurrence identities and unit residues it needs.

The initial three-edge probe only searched anchors down to -3. It left
56 apparent target exceptions, all resolved by the exact anchor -4.
The four-edge probe left eight targets after primes through 97. Seven
are removed by modulus 107, and the eighth by modulus 139; all required
orbits close far below the unchanged 10000-state cap. The final anchors
include -5. These are recorded refinements of the proof search, not
assumptions inferred from a larger finite trajectory scan.

## 5. Final digit checks and the sharpness witness

Once a center form leaves a nonnegative index, its base is exactly
`b=-D_n/C_n`; nonintegral, small, and chain-inaccessible bases are
discarded. For every remaining distinct `(suffix length,n,b)` triple,
reconstruct the hierarchy state and explore all legal carry edges to
that exact suffix length. The first layer uses all 16 allowed exits;
subsequent layers use all 256 assignments and check every original
digit column for integrality and range. State merging preserves an
existence witness and does not identify unequal digit states.

Every frontier is recorded by its size, number of outgoing edges, and
ordered digest. The final odd/even center conditions are checked before
returning a witness. There is no other pruning and no frontier cap.
The three-edge frontiers have no acceptance. The four-edge frontiers
accept only the two binary rows in Section 1. Each accepted word is
then replayed through the full fixed-width reverse-and-add core identity.

Together with the two older rows this completes the stated at-most-four
classification. The five-edge base-27026 witness is also replayed through
the full identity, establishing sharpness of the nonbinary lower bound.
This does not assert that every five-edge suffix or every nonbinary
base accepts.

## 6. Reproduction and evidence boundaries

```bash
python3 scripts/certify_dyadic_four_suffixes.py
python3 scripts/validate_dyadic_four_suffixes.py
```

The compressed certificate is `results/dyadic_four_suffixes.json.gz`.
It retains every distinct form with its multiplicity, every necessary
norm bound or divisor reduction, all used closed modular orbits, anchor
indices, exact candidate triples, and complete numeric frontier summaries.
The certificate contains 744,201 norm-bounded forms and 26,775
conic-reduced forms, sharing 576 complete modular orbits with 13,976
states. There are 194 surviving center-form candidates, representing
30,493 overenumerated word/parity cases. They reduce to 76 numeric
frontiers with 292 layers and 1,209 retained digit states in total.
Only the two four-edge binary cases accept. Its source map binds the
frozen prerequisite packages. Important steps
are exact affine aggregation, the norm/divisor alternatives, recurrence
lifting, and full digit checks; no statistical extrapolation is used.

The independently reconstructed validation report is separate from the
producer. Repository integrity checks and regression tests are also
separate evidence. All earlier source-bound proof packages remain frozen.
