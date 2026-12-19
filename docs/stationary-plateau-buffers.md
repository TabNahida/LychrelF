# Stationary radial buffers give unbounded finite plateaus

## Result and scope

In each base

```text
4, 10, 12, 16, 18, 22, 28, 34
```

the compressed last-digit-one core plateau has arbitrarily long finite
continuations. More precisely, the carry certificates below provide a
periodic radial sequence S such that any word whose first K opposite digit
sums match S completes at least K plateau maps, for every K >= 1. Width
and every leading zero are retained. The center between those pairs is
arbitrary, of either parity, and may be empty.

In base four the sequence is simply `(2,1,4)` repeated. One explicit family,
written most significant first, is

```text
V_k = (001)^k 2 (312)^k, width 6k+1, k>=1.
```

Every V_k completes at least 3k plateau maps. Thus a width-independent
uniform bound like the proved ternary and quinary bounds is impossible
in base four, and likewise in the seven other listed bases. Even a fixed
number of required plateau predecessors does not restore such a bound.

This changes the initial finite word as the requested duration grows.
It does not prove that one finite word has an infinite plateau. Neither
a normalized core cycle, an ordinary Lychrel number, nor a decimal
Lychrel proof follows. The decimal result concerns the same fixed-width
partial core architecture as all other bases here.

## 1. Actual map, radial sums, and the initial carry

The [physical compression identity](one-digit-plateaus.md) gives, for
W=bV+1 with V of width m,

```text
H=V+R_m(V)+1,
P_b(V)=H+R_m(H), at width m+1, provided H<b^m.
```

A successful P map is one raw core map that keeps last digit one. The
output width is m+1 even when its top digit is zero. We use Z_1 for the
first, nongrowing addition and F_0 for the second, growing addition.

Write s_i=v_i+v_(m-1-i), numbering pairs from the outside. Each s_i is
between zero and 2b-2; it need not be a legal individual digit. Every
such list is realizable: choose low digit min(s_i,b-1) and high digit
s_i-min(s_i,b-1). The opposite sums and explicit finite center determine
the entire first addition, hence the whole next word.

If s_0<=b-2, Z_1 always succeeds: its top column has total at most b-1,
including the possible incoming carry. This argument holds at width two
and with any longer center. Our buffer patterns all satisfy this strict
outer condition. Width zero or one cannot contain even one disjoint pair
and is outside the buffer hypothesis.

## 2. A five-coordinate necessary carry transducer

A state `(c,d,e,f,k)` records the low incoming and high outgoing Z carries
c,d; the low incoming and high outgoing F carries e,f; and a pending high
F digit k. Initial states are

```text
(1,0,0,0,0), (1,0,0,1,1).
```

The first two entries impose Z_1's increment and terminal carry zero.
The last three enumerate both terminal F carries and retain its new high
digit. That pending digit is essential because F grows by one place.

For input pair sum s, enumerate inward high carry bits d',f'. The exact
column equations are

```text
c', u = divmod(s+c,b),
v = s+d'-b*d,                 require 0<=v<b,
t = u+v,
e', a = divmod(t+e,b),
z = t+f'-b*f,                 require 0<=z<b.
```

Emit radial output sum a+k and move to `(c',d',e',f',z)`.
Both u and v are digits of H at opposite columns. The second addition
therefore uses t at both of those columns. It pairs low output a with
the pending high output k, rather than z, because the whole output has
gained a digit.

Every actual P map induces a path on these equations for every complete
input pair it exposes. The finite center imposes further compatibility,
but this necessary relation deliberately permits all inward carries.
No assertion that every transducer path has a valid finite center is
needed for the buffer theorem. Actual map existence comes from the
outer bound in Section 1; the graph then restricts its output.

## 3. How to certify an arbitrarily deep stationary buffer

For a periodic pattern S of length r, add a phase j modulo r to each
state, force the next input sum to be S_j, and advance j by one. Start
at phase zero with both initial states above. Enumerate every reachable
state and every legal edge, including edges emitting the wrong sum.

For each certified pattern the complete finite graph has this property:

> Every edge whose emitted sum differs from S_j ends at a vertex with
> no outgoing edge for the next required input symbol.

Consequently a path reading K input pairs must emit the correct sum
on its first K-1 edges. An incorrect edge earlier would prevent reading
the next pair. For an actual map these K input pairs are disjoint and
its output has at least 2K+1 digits, so the first K-1 output pairs are
also disjoint. This includes an empty original center.

Thus the exact implication is

```text
K matching radial pairs -> defined P map -> K-1 matching radial pairs.
```

At K=1 the output condition is vacuous but existence still holds. Induction
gives K successive maps. The buffer shrinks by one certified pair each
step while the complete word grows by one digit; the theorem is a lower
bound on duration, not an exact lifetime formula.

Every K-pair prefix has finite realizations. For any duration T choose
K>=T and use the split in Section 1, with any finite center. For any
fixed predecessor depth h, choose K>=h+T and take the state after h
maps: it has h genuine plateau predecessors and at least T more maps.
These are compatible arbitrarily long finite histories, not a single
finite seed certified for all time. Compactness could produce a formal
infinite radial object, which is not an ordinary finite integer.

## 4. Explicit quaternary calculation and its innermost uncertainty

For input sums `214214...`, none equals the critical value b-1=3.
The first-addition low digits are `310310...`: its low carry starts at
one and then repeats `0,0,1`. Through depth K-2, the first-addition high
digits in outside-in order are `220220...`. The next known input column
fixes each incoming high carry.

The innermost known pair may have an unknown incoming high carry.
The second-addition pair sums therefore are exactly `530530...` through
depth K-2, with this final uncertainty:

| Final depth modulo 3 | Possible final second-addition pair sum |
| --- | --- |
| 0 | 5 or 6 |
| 1 | 2 or 3 |
| 2 | 0 or 1 |

A sum 5 or 6 forces a carry, while 0 or 1 kills it. In particular the
critical sum 3 immediately outside a residue-two column receives carry
zero. This is why uncertainty at the finite center cannot propagate
past the last discarded pair.

The low second-addition ray is `101101...`; its leading overflow is one
for every K>=1, and its high ray is `113113...` where pairs are guaranteed.
Their sums are `214214...`. The complete necessary graph has 12 states
and 12 edges. Seven edges have an incorrect output, and every one ends
at a dead vertex for the next required input. The three repeating
correct states are

```text
(1,0,0,1,1) --2/2--> (0,0,1,0,1)
(0,0,1,0,1) --1/1--> (0,1,1,0,3)
(0,1,1,0,3) --4/4--> (1,0,0,1,1).
```

Here each label is input sum/output sum. The finite graph proof includes
all additional guesses; the three displayed edges alone would not
justify the universal center claim. The leading F carry is one even at
K=1: the first-addition outer digits are 3 and either 2 or 3, whose sum
forces overflow. At K=1, no output pair is promised.

For the displayed family V_k, independent literal iteration gives:

| k | Initial compressed width | Successful plateau maps before exit |
| --- | --- | --- |
| 1 | 7 | 12 |
| 2 | 13 | 19 |
| 3 | 19 | 26 |
| 4 | 25 | 33 |
| 5 | 31 | 39 |
| 6 | 37 | 46 |
| 7 | 43 | 53 |
| 8 | 49 | 59 |

The tempting early fit `7k+5` already fails at k=5. Only the lower bound
3k is proved for all k. Exit from P means leaving last digit one, not
failure of the full raw core map and not reaching a palindrome.

## 5. Systematic fixed-ray search in bases three through 36

Before choosing a periodic input, require output sum=input sum on each
edge of the five-coordinate transducer. Enumerate the complete graph
reachable from the two initial states. Any formally stationary infinite
radial ray gives an infinite path here; an acyclic graph excludes it.
A cyclic graph alone is not a finite realization or a robust-buffer
certificate. We therefore additionally build the unrestricted-output
phase graph in Section 3 for every selected loop.

In this completed base range, the only graphs with a cyclic component
are the eight positive cases below. Each has a loop through the
terminal-carry-one initial state, and the selected shortest loop passes
the one-pair-loss certificate. The graph enumeration has no width cap,
but the base range is finite.

| Base | Periodic radial sums | Phase-graph states and edges |
| --- | --- | --- |
| 4 | 2,1,4 | 12,12 |
| 10 | 7,12,13,11,5,7,4,10 | 32,32 |
| 12 | 9,14,17,10,13,8,5,12 | 32,32 |
| 16 | 13,19,8,12,21,19,22,17,11,7,16 | 44,44 |
| 18 | 15,21,10,13,8,18 | 24,24 |
| 22 | 19,25,14,13,16,10,22 | 28,28 |
| 28 | 25,31,20,13,28 | 20,20 |
| 34 | 31,37,25,48,38,23,19,27,45,43,46,41,17,30,40,20,25,16,34 | 76,76 |

In each of the other bases from 3 through 36, there is no stationary
radial ray in this precise transducer sense, at any radial depth. This
does not exclude time-periodic rays, changing buffers, arbitrarily long
plateaus by another mechanism, or an infinite plateau. In particular
base six requires a different pattern or a temporal cycle.

Every listed base congruent to four modulo six is positive. This finite
observation is not used as an all-base theorem. Extending the carry
construction symbolically in b is a separate next question.

## 6. Rejected approaches and verification

Adding the 178-state radial first-image filter to the earlier quaternary
boundary refinement left its recurrent layers unchanged: radius 14 still
had 768 vertices and 957 edges, with 185 cyclic vertices; radius 15
exceeded the unchanged 1000-candidate cap with 1128 candidates. No
conclusion was drawn from that cap. The explicit buffer now explains
why searching for a uniform finite plateau bound in base four cannot
succeed, regardless of the boundary budget.

The producer saves every reachable fixed-ray and phase-graph edge.
The independent validator solves all four column equalities by enumerating
carry bits, checks completeness of edges and reachable states, and
verifies SCCs in both directions with their exact condensation ranks.
It checks the one-pair-loss property on all incorrect edges, rather than
only on a selected correct cycle. Its arithmetic imports no new producer
module. The prior 1019 non-overview manifest bindings remain unchanged.

Independent finite controls enumerate all 10,773 quaternary boundary
splits with K=1..6 and every center of width zero, one, or two. Further
controls check all such center values for a canonical split in every
positive base, through two whole pattern periods plus one pair, and
replay seeds for their entire guaranteed duration. These checks exercise
finite centers and leading zeros; the unrestricted conclusion follows
from the carry argument and complete graphs, not a finite-width census.

Mutation tests reject a missing fixed edge, an omitted incorrect buffer
edge, an altered output, a zero-loss claim, and a false infinite-seed
claim. The finite lifetimes above are independently replayed and kept
separate from the universal bound.

```sh
python3 scripts/certify_stationary_plateau_buffers.py
python3 scripts/validate_stationary_plateau_buffers.py
python3 -m unittest tests.test_stationary_plateau_buffers -v
```

Artifacts:
[certificate](../results/stationary_plateau_buffers_certificate.json.gz),
[independent validation](../results/stationary_plateau_buffers_validation.json),
[implementation](../lychrelf/stationary_plateau_buffers.py).
