# Even-base absorption and exclusion of quaternary core cycles

## 1. Results and scope

The fixed-width partial core map is

```text
z=w+b*R_n(w)+b-1-b^n,
F(w)=z+R_(n+1)(z)+1,
```

with both z and F(w) required to fit width n+1. Normalization removes
all pairs E(X)=(b-1) X 0. All widths and leading zeros are retained.
The following statements concern this core architecture, not unrestricted
ordinary reverse-and-add trajectories.

1. In every even base b>=2, an absorbing core step whose source last
   digit is b/2 cannot remove exactly two E pairs and leave normalized
   last digit one. A six-edge carry table describes every successive
   guard pair inside that absorption.
2. In base four, no **normalized core-map image** follows the two-map
   source itinerary 1,2 with absorption on the second map.
3. Consequently base four has no normalized core cycle of any period,
   at any finite width. Every indefinitely defined normalized core orbit,
   if one exists, eventually stays on last digit one forever.

These results do not prove termination of all quaternary core orbits.
They leave open an infinite aperiodic last-digit-one plateau. In
particular a finite upper bound on all plateau durations is not assumed.
No new ordinary Lychrel family is asserted.

The odd-base two-guard absorption theorem does not extend to even bases.
Actual normalized images in bases four and six can absorb exactly one
pair. Base six also has actual image trajectories with source itinerary
1,2,3 followed by absorption, so the quaternary exclusion is not a
uniform assertion about all even bases.

## 2. Complement coordinates and normalization of an image

Use the frozen [complement identity](core-endpoint-dynamics.md):

```text
c=b^n-1-w,
t=c+b*R_n(c)+1,
c'=t+R_(n+1)(t)-b^(n+1).
```

The domain is 1<=t<b^(n+1) and t+R_(n+1)(t)>=b^(n+1).
Thus the complement map is G=A Z1 L0, with A prepending zero,
Z1 adding the word to its reversal plus one without overflow, and
L0 performing an overflowing reverse-add and discarding its leading
one. Complement padding is Q(X)=0 X (b-1).

Write J_b=L0(U), where U is the language of all finite words and the
L0 domain is retained. Every raw complement image lies in J_b.
Crucially, J_b is closed under removing Q pairs. To see this, if the
outer output pair of L0(t) is Q, the common opposite input-digit sum
is b-1. The outgoing low carry remains zero and the incoming high
carry is one. Removing the opposite input digits therefore leaves
another overflowing L0 addition, with exactly the stripped output.
This argument iterates. A completely stripped empty output is impossible:
its middle carry would have to be both zero and one. The one-digit
center retains the exact carry equation, as in the frozen endpoint lemma.

Hence every **normalized** complement image also belongs to J_b.
This closure is what permits the image obstruction below to apply after
normalization. Composing raw source-digit restrictions across an
unaccounted padding removal would not justify that conclusion.

## 3. The even absorption branch

Put b=2q. For a positive source last digit d, the complement last digit
is b-1-d. The first addition has outer low digit b-d and outer high
digit b-1-d+e, where e is the carry entering its high column. The
opposite sum in L0 is therefore

```text
s=2b-1-2d+e.
```

A removable Q requires s=b-1, so d=q and e=0. The alternative e=1
at d=q can give a defined **nonabsorbing** output with last digit b-1;
that output has no defined successor when b>=4. Thus a defined step
from q need not absorb. Its absorbing branch must be specified.

In the absorbing branch the outer digits of t are q and q-1. The
first Q pair leaves incoming low carry zero and outgoing high carry
zero for the first addition on the remaining interior. Meanwhile the
second addition retains its outside carries zero and one.

At a subsequent pair of columns let (u,v) be the first addition's
outside low incoming and high outgoing carries. Let k be the next low
carry, beta the next high inward carry, and S the common opposite input
digit sum. The two t digits are

```text
l=S+u-b*k,
h=S+beta-b*v.
```

Another Q output pair requires l+h=b-1. Since b is even,

```text
beta=1-u,
S=q*(1+k+v)-1.                                      (1)
```

Keeping 0<=l,h<b and 0<=S<=2b-2 leaves exactly this table. The new
first-addition outside carries are (k,beta).

| Current (u,v) | Next (k,beta) | Required S |
| --- | --- | --- |
| (0,0) | (0,1) | q-1 |
| (0,1) | (0,1) | b-1 |
| (0,1) | (1,1) | 3q-1 |
| (1,0) | (0,0) | q-1 |
| (1,0) | (1,0) | b-1 |
| (1,1) | (1,0) | 3q-1 |

Of the eight bit choices left by (1), the omitted (0,0),k=1 choice
has low digit -1, and the omitted (1,1),k=0 choice has low digit b.
Every listed affine digit and sum satisfies its required range for all
integer q>=1. This is an exact local necessary-and-sufficient table;
whole finite-word realizability still requires the finite center.

## 4. Exactly two guards cannot return to last digit one

After the first Q pair, the first-addition carry state is (0,0).
After a second it is necessarily (0,1), by the table. Suppose exactly
two Q pairs are removed and the residual core ends in one. Its
complement therefore ends in b-2.

If the residual has at least two digits, the L0 endpoint lemma forces
the two opposite t digits to have sum 2b-2. They must both equal b-1.
But with first-addition outside carries (0,1), this would require

```text
S-b*k=b-1,
S+beta-b=b-1.
```

For k=0 the first equality gives S=b-1 and the second beta=b,
which is not a carry bit. For k=1 it gives S=2b-1, larger than the
maximum input-digit sum 2b-2. Both alternatives are impossible.

If the residual is a single digit, the second addition instead requires
2*t_center-b=b-2, hence t_center=b-1. The first addition's center
would require 2*x=2b-1 because its outside carries are (0,1), an odd
number on the right. This is also impossible. The residual cannot be
empty by Section 2. These cases prove the all-width, all-even-base
statement, including both finite-center parities.

The source-last-digit hypothesis d=b/2 is necessary. Zero-ending sources
lie outside this obstruction: base-two 6/4, base-four 44/4, and base-six
138/4 each have a defined map removing exactly two E pairs and leaving
1/1. Such zero-ending words cannot be normalized core-map images by
the endpoint theorem, but arbitrary starting words can have last digit
zero. The certificate and validation explicitly record the source scope
as `exact_two_guard_obstruction_source_last_digit: "b/2"`; the all-even-base
flag always has this restriction.

The certificate additionally proves the base-four and base-six instances
with exact inverse finite languages. The target is Q^2 applied to a
nonempty word whose complement last digit is b-2. That last digit
prevents a third Q pair. Inverting G with source last digit q yields
the empty language in each base. This independently checks the two
concrete bases; the algebra above supplies the unrestricted base parameter.

One guard and three guards can both leave last digit one. Examples are
base-four 26/3 -> 1/2 with one guard, and 3338/6 -> 1/1 with three;
base-six 41493/6 -> 1/1 also removes three. Fractions here denote
value/width, not rational numbers.

## 5. A complete quaternary image obstruction

Let T=Q(U), the language of outputs with at least one guard pair. Begin
with T and invert the two core maps whose chronological source last
digits are 1,2. The reverse compiler order is source 2, then source 1.
The resulting reduced DFAs have respectively 21 and 121 states.
They recognize exactly the complement inputs that follow that raw
itinerary and end in absorption.

Now invert just L0, with unrestricted source words, from the latter
language. Its inverse is empty: three NFA states, two nonempty subsets,
and one rejecting reduced DFA state. Thus

```text
J_4 intersect Pre_(G with source1)(Pre_(G with source2)(Q(U)))
    = empty.                                        (2)
```

Every normalized core image has complement in J_4 by Section 2.
A map with source last digit one cannot remove padding in base four,
so the first step of this itinerary introduces no normalization mismatch.
The second step tests the existence of any absorption before stripping it.
Equation (2) therefore excludes exactly the claimed normalized itinerary.

The finite language proof retains the old 20,000-state cap. Each reverse
core operation is compiled as inverse L0, inverse Z1 with the correct
first source symbol, then inverse A. For opposite source digits a,z,
the first two inverse stages solve the exact equations

```text
b*c_next+low=a+z+c,
high=a+z+d_next-b*d.
```

At a center of width r in {0,1}, require
`floor((2*x+c)/b^r)=d`; this is checked for the empty and every one-digit
center. Inverse A retains a pending high digit, initially zero, including
its one-digit shift at both center parities. The frozen
[odd-core inverse compiler derivation](odd-core-descent.md#1-complement-coordinates-give-an-exact-inverse-compiler)
applies in even bases without changing these equations.

The independent validator reconstructs the NFAs by solving backward from
output digits. It compares their complete languages with the saved DFAs;
it imports no new producer arithmetic. Empty-language conclusions are
made only after completed equivalence checks.

The image hypothesis matters. The base-four endpoint-admissible word
29/3 has last digit one and first digit one, and follows

```text
29/3 -> 106/4 -> raw 804/5 -> normalized 9/3.
```

Its source itinerary is 1,2 and the final step removes one pair.
Consequently 29/3 is not in the normalized core-image class, despite
passing the endpoint test. Source endpoint restrictions alone do not
prove (2).

## 6. No quaternary normalized cycle of any period

Every normalized image has nonzero last digit. In base four, an image
with last digit three has no defined successor. A source with last
digit one can only go to one or two, without padding. If it stays at
one, its width increases by one. If it reaches two, (2) says the next
map cannot absorb. A defined nonabsorbing next map reaches digit three,
which then fails. Thus an indefinitely surviving image at digit one
must remain at digit one forever.

A surviving source at digit two must absorb: its nonabsorbing branch
would reach three and fail. Each absorption removes at least one pair,
so its normalized width changes by 1-2a<=-1. Infinitely many consecutive
digit-two sources are impossible at finite initial width. Therefore
an indefinitely surviving normalized image eventually reaches digit
one and stays there forever. An arbitrary starting word reaches the
normalized-image class after its first defined map.

This excludes every normalized periodic orbit. A cycle containing digit
one would remain there and strictly increase width; a cycle avoiding
one would remain at two and strictly decrease width. Neither returns
to its starting word. This proof does not assume a plateau duration
bound and does not exclude an infinite aperiodic plateau. At most m-1
absorptions can precede the permanent plateau in any surviving normalized
image orbit of initial width m.

## 7. Base six and counterexamples to stronger transfers

The two-pair minimum from odd bases fails on actual images:

```text
base 4: 9/2 -> 26/3 -> 1/2, final absorption count 1;
base 6: 14/2 -> 135/3 -> 29/2, final absorption count 1.
```

Base six also admits an actual image with the otherwise tempting
quaternary-style forbidden episode:

```text
13/3 -> 211/4 -> 1658/5 -> 21981/6 -> 1693/5.
```

The first four arrows are defined normalized core maps. From the image
211/4, the chronological source last digits are 1,2,3; the final map
removes one guard pair. No six-base cycle or infinite orbit is claimed.

An exploratory inverse query for the longer base-six raw itinerary
1,1,2,3 with unrestricted absorbing output reached the unchanged
20,000-state head-alignment budget at 20,005 states. That incomplete
query is not a certificate dependency and proves no exclusion. A
finite control already realizes this itinerary, so increasing the cap
would not establish its emptiness. A base-four query first found the
weaker raw itinerary exclusion 1,1,2; inspecting its final inverse
revealed the stronger image obstruction (2).

## 8. Reproduction and preservation

```sh
python3 scripts/certify_even_core_absorption.py
python3 scripts/validate_even_core_absorption.py
python3 -m unittest tests.test_even_core_absorption -v
```

The saved [certificate](../results/even_core_absorption_certificate.json.gz)
and [independent validation](../results/even_core_absorption_validation.json)
bind the sources, this derivation, the tests, and the frozen descent
checkpoint. Validation checks the symbolic affine carry table for all
q>=1, complete inverse-language equivalences, finite-center cases, and
the selected literal integer controls. Mutation tests corrupt carry
transitions, a source-digit restriction, finite-language acceptance,
and the scope of the termination claim.

All 1019 non-overview bindings of the descent checkpoint are preserved;
its SHA-256 is
`79a395d1cfb589e86dc12e09fe86cec6797fe95d7a2115785c31f82ac5c0c069`.
Only new files belong to this package. No full regression is rerun by
this package's focused validation.
