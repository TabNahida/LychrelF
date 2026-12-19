# Every ternary and quinary normalized core orbit terminates

## Result and scope

For bases three and five, the fixed-width core map

```text
z=w+b*R_n(w)+b-1-b^n,
F(w)=z+R_(n+1)(z)+1
```

has no indefinitely defined orbit, at any finite initial width. Both z and
F(w) must fit width n+1. Normalization removes every exterior pair
E(X)=(b-1) X 0. The frozen padding identity preserves definedness, so the
result applies equally to raw and normalized core iteration.

For an arbitrary width-n input, the number of successful core maps is at
most 11(n+1) in base three and 13(n+1) in base five. These convenient linear
bounds are not asserted sharp. In particular there is no normalized core
cycle of any period in either base.

This is a theorem about this partial core architecture. A failed core map
still has an ordinary reverse-and-add continuation outside the architecture.
The theorem does not show that every ordinary ternary or quinary trajectory
reaches a palindrome. No new ordinary Lychrel family is asserted.

The proof has two finite-language ingredients and an integer descent:
sharper last-digit-one plateau bounds, mandatory padding at a plateau exit,
and a partition into bounded-length blocks that strictly decrease width.
Every finite graph and language check retains all legal carries and its
finite-center equations; no bounded-width census proves the unrestricted
statement.

## 1. Complement coordinates give an exact inverse compiler

The [complement identity](core-endpoint-dynamics.md) writes

```text
c=b^n-1-w, B=b^(n+1),
t=c+b*R_n(c)+1,
c'=t+R_(n+1)(t)-B.
```

The exact domain is 1<=t<B and t+R_(n+1)(t)>=B. Let A prepend one leading
zero, Z_alpha add a word to its reversal plus alpha with terminal carry
zero, and L_alpha do so with terminal carry one, discarding that carry.
All operations retain fixed widths. Then the complement map is

```text
G = A Z_1 L_0, executed in written order.              (1)
```

Indeed A(c)=0c has value c and width n+1, with reversal b R_n(c).
Its incremented sum is positive automatically. Complement padding is
Q(X)=0 X (b-1). Removing E from a core is exactly removing Q from its
complement.

Use actual outside-in digit pairs, not the plateau's pair-sum quotient.
The alphabet has b^2+b+1 symbols: low+b*high for a pair, b^2 for an empty
center, and b^2+1+x for a one-digit center x. A valid encoding has zero or
more pairs followed by exactly one center symbol.

For a target DFA state q and inward carry configuration (c,d), invert one
Z or L row by enumerating inward high carry d' and computing

```text
c', low = divmod(a+z+c,b),
high=a+z+d'-b*d, require 0<=high<b.                     (2)
```

Advance q by the output symbol low+b*high. Initially c=alpha and d=0 for
Z, or d=1 for L. At a remaining center of width r in {0,1}, with x=0
when r=0, require

```text
floor((2x+c)/b^r)=d,
output center=(2x+c) mod b^r.                          (3)
```

Thus each accepting inverse path is a whole legal finite addition. The
center equality couples the two inward carries; omitting it would not
prove a whole-word preimage.

To invert A, keep a pending high digit k, initially zero. A source pair
(a,z) emits (a,k), then replaces k by z. An empty source center emits
the one-digit center k. A source center x emits pair (x,k), then the
empty center. This is the exact one-digit width alignment of prepending
zero, including one-digit and empty source cases.

The source last digit is known in every application. If its original
core digit is d, the input to Z_1 in (1) begins, in outside-in encoding,
with the pair (b-1-d,0). The compiler fuses this restriction into Z_1's
first edge. It rejects centers at that first edge, since the original
source is nonempty. This is an exact restriction, not heuristic pruning.
The reverse compiler order is L_0, Z_1, then A.

## 2. Sharper plateau bounds without a larger boundary budget

Retain the physical compressed plateau

```text
W=bV+1,
H=V+R_m(V)+1,
P_b(V)=H+R_m(H), width m+1, provided H<b^m.
```

The [preceding certificate](plateau-boundary-termination.md) proved bounds
17 and 14. Two changes give 9 and 8 respectively.

First retain a radial output-language superset I of P_b. Its saved DFAs
have 37 states in base three and 67 in base five. Only the superset claim
is needed. It is independently certified by the exact empty preimage

```text
Pre_Z1(Pre_F0(complement(I))) = empty.                  (4)
```

The F_0 preimages minimize to 43 and 45 states; the following Z_1
preimages are empty. A true output therefore cannot be rejected by I.
At a boundary of radius r, feed the actual opposite digit sums into I;
a missing transition rules out that boundary. There is no claim that
passing a prefix realizes a finite center.

Second retain all admitted boundary vertices through radius R-1 instead
of retaining only recurrent vertices at every layer. At the final radius
R, lift only vertices in a cyclic component, retaining only edges that
project to an internal component edge. The existing actual-digit F_0
image-prefix filter is also retained. The same column relation is used:

```text
C=b^r, lowH=(a+R_r(z)+1) mod C,
highH=z+R_r(a)+c<C, c in {0,1},
newlow=(lowH+R_r(highH)) mod C,
newhigh=floor((highH+R_r(lowH)+d)/b), d in {0,1}.        (5)
```

Independent c,d choices add edges and cannot remove a real transition.
Input image width at least 2R+1 guarantees disjoint blocks and R complete
preimage pairs at every required radius.

| Base | Radius | Vertices | Edges | Condensation rank |
| --- | --- | ---: | ---: | ---: |
| 3 | 1 | 5 | 8 | 4 |
| 3 | 2 | 24 | 40 | 5 |
| 3 | 3 | 118 | 197 | 8 |
| 3 | 4 | 577 | 965 | 8 |
| 3 | 5, cyclic lifts only | 3 | 0 | 0 |
| 5 | 1 | 9 | 18 | 7 |
| 5 | 2 | 80 | 152 | 7 |
| 5 | 3, cyclic lifts only | 5 | 0 | 0 |

At the penultimate radius the only cyclic component is a singleton with
one self edge. Any actual traversal of that self edge would lift to an
edge in the final graph. That graph has no edges. The self edge is thus
unrealizable at the stated widths and can be removed. Every remaining
component is a singleton, and condensation rank is an exact longest-path
bound for the resulting DAG: eight and seven further continuations from
a sufficiently wide image.

One initial continuation handles arbitrary inputs of widths at least
10 and 6. The frozen complete short-input profiles cover all smaller
widths, with maxima seven and six. The independent checker also replays
all 33,430 original short integers. This proves the all-width bounds

```text
base 3: k<=9 successful last-digit-one continuations,
base 5: k<=8 successful last-digit-one continuations.   (6)
```

All completed graphs stay below the unchanged 1,000-candidate cap. The
extra predecessor condition (4), together with keeping transient paths,
is responsible for the improvement; no numerical trajectory cap is used.

## 3. Mandatory padding at the first absorption

Let k count successful plateau continuations, before the exit step that
changes last digit one to two. No E padding is removed during those k+1
steps. In base three, the next defined map must absorb padding. In base
five, a defined next map from digit two goes to digit three or four;
four has no valid successor. A surviving path therefore reaches three,
whose next defined map absorbs padding.

Let a be the number of E pairs removed at that first absorbing step.
The exact compiler proves these implications:

| Base | Source itinerary, chronological | Mandatory a |
| --- | --- | --- |
| 3 | 1,2 | at least 3 |
| 3 | 1,1,2 | at least 5 |
| 3 | 1,1,1,1,2 | at least 6 |
| 5 | 2,3 | at least 3 |
| 5 | 1,1,1,2,3 | at least 5 |

The entries are input last digits of successive maps. Every indicated
map must be defined. For example, the third row applies whenever k>=3:
take the final three plateau continuations, their exit step, and the
first absorbing step. Earlier plateau history is irrelevant.

To certify a row with bound a>=p, start from the regular language of
complement outputs lacking p initial Q pairs, and invert the indicated
source itinerary in reverse order. The final language is empty. The
numbers of states after each complete G preimage are:

```text
base 3, a>=3: 11,1(empty),
base 3, a>=5: 23,25,1(empty),
base 3, a>=6: 29,36,79,288,1(empty),
base 5, a>=3: 18,1(empty),
base 5, a>=5: 38,32,38,73,1(empty).
```

One additional exact language distinguishes the final digit. In base
five there is no defined itinerary 1,1,2,3 whose first absorbing output
has exactly five E pairs and then a normalized last digit one. Start
from Q^5 applied to words with complement last digit three. Its inverse
sizes are 38,62,430,1(empty). Therefore

```text
base 5, k>=1, next normalized last digit one => a!=5.  (7)
```

The target's nonempty remaining center is explicit. Its low digit three
prevents a sixth Q pair, so (7) is about exactly five, not at least five.
Every largest reduced language in these completed certificates has at
most 430 states; all product, subset, and head-alignment constructions
remain below their unchanged 20,000-state caps.

## 4. Absorption from a normalized image at the top digit

Write q=(b+1)/2 for an odd base b>=3. If a normalized core-map image
ends in q, its first digit is q-1 or q by the
[endpoint theorem](core-endpoint-dynamics.md). Every defined next map
removes at least two E pairs.

Here is the carry reason. In complement coordinates the last digit is
u=(b-3)/2 and the first digit h is u or u+1. In t=Z_1(0c), the low
outer digit is u+1 and generates no carry. The high outer digit is u+e,
where e is the carry entering the high column. The overflowing second
sum requires e=1 and outer sum 2u+2=b-1. Its first output pair is Q,
with outside low carry zero and high carry one.

For the next pair of columns of t, put S=c_1+h. Its low incoming carry
is zero, and its high outgoing carry is one. The first addition therefore
requires S>=b-1. If S=b-1, the two t digits are b-1 and zero, so the next
output pair is another Q. If S>=b, their sum is

```text
2S-2b+beta <= 2*((3b-3)/2)-2b+1 = b-2,
```

where beta is a bit. Such a sum cannot support the required outgoing
high carry one in the second addition. Thus only the second Q case
can be defined. At width one, the two digits of t are u and u+1, whose sum is
b-2, so overflow is impossible. At width two, the middle column of the
first sum is 2h<=b-1 and produces no carry; again the outer sum is b-2. At width three, two removable pairs would leave an empty
normalized output, forbidden by the endpoint theorem. The argument
therefore covers all finite widths.

The certificate separately verifies the needed base-three and base-five
instances: invert outputs with fewer than two Q pairs, restrict the source
last digit to q and first digit to q-1 or q, and obtain the empty language.
The unfiltered inverse DFAs have six and nine states.

## 5. Descending blocks in base three

Start at any normalized image of width n. Its last digit is one or two.
A defined step from digit two removes at least two pairs, decreasing width
by at least three. A digit-one episode consists of k plateau continuations,
one exit to digit two, and a first absorbing map if that map is defined.
Its total length is k+2 and its width change is k+2-2a.

By (6), k<=9. Section 3 gives:

```text
k=0:    a>=3, width change <=-4,
k=1,2:  a>=5, width change <=-6,
k=3..9: a>=6, width change <=-1.
```

Every completed episode strictly decreases width and uses at most eleven
maps. It may end at either last digit; the same alternatives can then be
applied again. If a map fails during an episode, at most ten preceding
maps in that final unfinished episode were successful. This is a complete
partition of every defined path after its first normalized image.

## 6. Descending blocks in base five

An image has last digit one, two, three, or four. Digit four fails on the
next attempt. A defined map from digit two goes to three or four without
padding. If it goes to three and the following map is defined, Section 4
removes at least two pairs: the two-step block decreases width by at least
two. A defined map from digit three alone decreases width by at least three.

For a digit-one episode, k<=8. A surviving exit path reaches digits two,
then three, then its first absorbing output, after k+3 maps. For k=0,1,
a>=3 gives a strict decrease. For k=2..6, a>=5 also gives a strict decrease.

Only k=7,8 need an extra distinction. The first absorbing output has width
at most n+1, because a>=5. If it ends in one, (7) forces a>=6, so its width
is already below n. If it ends in three, append one defined map, which
removes at least two pairs and brings its width below n. If it ends in two,
append its defined two-to-three-to-absorption block, whose net decrease is
at least two, again bringing width below n. If it ends in four, or any
appended map fails, this is the terminal unfinished block.

Every completed block therefore strictly decreases width and has at most
thirteen maps. A terminal unfinished block has at most twelve successful
maps. No assumption that the next episode returns to digit one is needed.
The block may end at any normalized image and the same rule is reapplied.

## 7. Termination and explicit lifetime bounds

Normalized images are nonempty. Starting at image width m, every completed
block reduces this positive integer by at least one, so there are at most
m-1 completed blocks. With K=11 or 13, the final unfinished block has at
most K-1 successful maps. The remaining lifetime is bounded by

```text
K*(m-1)+(K-1)=K*m-1.
```

An arbitrary initial width-n word either fails immediately or reaches a
normalized image of width m<=n+1 after one successful map. Including that
map yields at most K(n+1) successes. Width zero fails immediately in both
bases. This proves termination, with no assumption of eventual periodicity,
no bound on a proposed period, and no initial-width cutoff.

## 8. Counterexamples, failed routes, and verification

Plateau exit does not always cause immediate failure. In base three the
width-eleven source 61279 exits and absorbs back to last digit one at
value 7, width 3, after two maps. In base five, width-eight source 79171
returns to last digit one at value 491, width 5, after three maps. These
examples support neither an infinite orbit nor the false immediate-failure
shortcut; their actual decrease is what the proof exploits.

A tempting padding-invariant scalar J=(b^n-w)^2/b^n is not monotone, even
under the endpoint and checksum candidate conditions. The base-three
candidate 2489/8 reaches 29/4 after two maps with J decreasing, while 1/2
reaches 29/4 with J increasing. The proof uses block width instead.

Attempting to prove a stronger padding bound independently for every
length up to the older plateau bounds was unnecessarily expensive. The
base-three target a>=9 reached a 20,005-state head-alignment frontier; the
base-five target a>=6 reached the 20,000-subset cap with 18,541 NFA states.
Composing the head alignment directly into the NFA still reached a 20,001
product cap. Intersecting intermediate bad-source languages with a radial
plateau-image condition also enlarged some products to the old cap. None
of these incomplete attempts is used as evidence of emptiness.

The completed proof instead uses sharper plateau bounds, a few short
suffix languages, and the exact-five exception (7). It requires no larger
resource limit. The two direct guard inversions are reproducible separately and their
incomplete outcomes remain separate from the certificate.

The independent validator reconstructs inverse transitions by solving
backward from output digits, checks complete NFA/DFA equivalence, replays
the prepend-zero center cases, and reconstructs both boundary graphs from
literal block addition. It verifies (4) using the frozen independent
radial inverse checker. Finite integer controls additionally replay every
small core until its exact domain failure, both returning-to-one witnesses,
and the stated lifetime bound. Corruption tests alter a center, an edge,
a source digit restriction, a width threshold, and a descent constant.
The saved validation covers 75 complete language equivalences, 13,376
integer core-language checks, 33,430 short plateau inputs, and 29,372 complete
small-input core lifetimes. Eight corruption and contract tests pass. The
finite lifetimes are implementation controls; the descent proof supplies
the unbounded-width quantifier. All 1003 non-overview bindings of the
plateau checkpoint remain unchanged.

```sh
python3 scripts/certify_odd_core_descent.py
python3 scripts/validate_odd_core_descent.py
python3 -m unittest tests.test_odd_core_descent -v
python3 scripts/probe_odd_core_descent.py
```
