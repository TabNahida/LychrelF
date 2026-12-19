# A finite-center entry threshold in every favorable base equal to one modulo four

## 1. The all-width conclusion

Let b=4t+1>5 be stationary-positive, let S be its stationary radial
root word, and let L be the number of pairs in S. Here stationary-positive
means that 5 is absent from the signed powers of two modulo 2b+7,
the frozen exact criterion for this root word to exist. For a retained-width
word C=(c,n), including leading zeros, the auxiliary map is

    v=c+R_n(c),
    Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

The S-depth of a finite word is the number of consecutive copies of S
at the outside of its radial pair sequence. This note proves, for every
initial width n and every defined time j, that

    S-depth(Q^j(C))=k>=1  =>  n>=2L+(2L-2)(k-1).       (1)

Equivalently, the depth is bounded by

    B_b(n)=max(0,1+floor((n-2L)/(2L-2))).               (2)

The conclusions include time zero. In particular, an initial word of
width below 2L can never acquire S, and every actual first entry from
width at least 2L occurs within two maps. The threshold 2L is attained
at time zero by a finite realization of S; no claim of a positive-time
entry witness at every base is needed. The value two is a uniform upper
bound on entry delay, and need not be a sharp rank in every base.

Every finite-center cycle of exact stationary S growth returns is
excluded, including cycles mixing different positive block counts.
This does not prove termination of arbitrary Q orbits and does not
construct an ordinary Lychrel number. The class b=3 modulo 4 and base
five are outside this theorem. No novelty claim is made.

## 2. Frozen prefix theorems and the remaining center problem

Pre denotes the necessary length-L inverse prefix relation with either
exterior Q root and unrestricted terminal carries. The frozen
[double-preimage theorem](odd-pulse-double-preimages.md) proves

    W3 -> W2 -> W1 -> S  =>  W1=S,                     (3)
    Pre^d(S)=Pre^2(S) for d>=2.

Set H=Pre^2(S). Since S->S, H includes S and Pre(S), and (3) implies
Pre(H)=H. Thus H is the complete necessary backward basin of S. A
finite actual Q step whose source has at least 2L digits supplies a
necessary edge, but the converse is not assumed.

The frozen [even-half first-carry rigidity theorem](odd-depth-transfer-invariants.md)
also says that in every complete chain X->Y->S, the carry path on
X->Y has the stationary reference first carries at every spatial phase.
In particular, at the last two phases they are

    phase L-1: (a,d)=(1,0),
    phase L:   (A,D)=(0,0).                           (4)

The reference states are C(k=m), with m=(b-1)/2, and the root A(k=1).
The last raw pair transition is included in this assertion.

Neither prefix result alone certifies a finite central closure. The
remaining question is whether a source of width 2L-1 can have an actual
Q output whose full radial word lies in H. The next two sections answer
it using the exact center equations, without extrapolating a numerical
base census.

## 3. A center-reflection embedding

Write a raw inverse carry state as (a,d,e,f,p). For an input pair sum x
and next carry state (A,D,E,F,P), the raw equations are

    u=x+a-bA,           v=x+D-bd,
    low=u+v+e-bE,       P=u+v+F-bf,
    output=low+p.                                     (5)

Every displayed digit must lie in 0,...,b-1, and 0<=x<=2b-2.
These equations are valid for the necessary prefix relation and do not
require a center. The exterior roots are (0,0,1,0,0) and (0,0,1,1,1).

Now suppose an actual source has odd width 2r+1. After consuming its
r exterior pairs, let its remaining middle digit be z and its carry
state be (a,d,e,f,p). Its exact central closure is

    u=2z+a-bd,
    low=2u+e-bf,
    0<=z,u,low<b,
    last output pair sum=low+p.                       (6)

Replace this last middle digit by one synthetic pair sum x=2z. Append
one edge of (5) with

    (A,D,E,F,P)=(d,a,f,e,low).                         (7)

Then the two first-addition digits in (5) both equal u, the two
second-addition digits both equal low, and its output is exactly the
last output pair sum in (6). The bound on z gives 0<=x<=2b-2, so all
raw inequalities hold. Consequently every actual odd-source Q step
embeds into a complete necessary prefix path of length r+1 by doubling
its center digit and reflecting both carry pairs at the last edge.

This embedding asserts a path in the necessary relation. It does not
assert that its synthetic input is the radial word of a finite Q
source with the same output. In fact, the reflected terminal carries
are exactly what will obstruct the hypothetical short source.

## 4. Uniform emptiness of the width-(2L-1) boundary

Assume for contradiction that an actual source of width 2L-1 maps to
a width-2L word Y in H. By the definition of H, choose necessary paths

    Y -> Z -> S.

Section 3 supplies an additional complete necessary path X*->Y, where
X* consists of the actual L-1 source pair sums and twice its center
digit. Therefore X*->Y->Z->S satisfies (3), which forces Z=S.
The particular embedded outer path is consequently the first path of
a complete chain X*->Y->S. The frozen first-carry rigidity theorem
applies to this path, not merely to some other witness for X*.

At phase L-1, (4) gives (a,d)=(1,0). The reflected center edge (7)
therefore gives (A,D)=(0,1). But (4) requires the final pair to be
(0,0). This contradiction proves

    exact finite Pre_(2L-1)(H) is empty.               (8)

The proof treats the exact language H rather than independent allowed
symbols at each position. It includes every center digit and both
exterior roots. It does not discard a terminal carry merely because
it would fail a later pair edge: its contradiction is the already
proved first-carry rigidity on a complete two-predecessor path.

There is a second, independent final contradiction after the same
three-chain reduction. The frozen first-preimage formula writes

    Y_i=S_i+m*(beta_i+d_i-1),

where m is even. The stationary reference identity S_i=r_i+r_(i+1)
and r_L=r_0 give sum_i S_i=2*sum_(i=0)^(L-1) r_i, which is even.
Thus every full width-2L word Y in Pre(S) has an even sum of its digits,
and hence an even integer value because b is odd. But every actual Q
output v+R_n(v)+1 is odd: reversal preserves parity in an odd base.
This contradicts the actual image condition. This second argument
checks the center obstruction without reusing terminal first-carry
rigidity; it still needs the reflection embedding to reduce H to
Pre(S). It was identified independently during mathematical review.

If an actual trajectory starts below 2L and later reaches S, it must
pass through widths 2L-1 and 2L because each defined Q step increases
width by one. Its width-2L word belongs to H: its subsequent actual
prefix path ends at S, and H is the complete necessary basin. Equation
(8) rules out the preceding step. Thus n<2L forbids S at every defined
time, including arbitrarily long trajectories.

## 5. Entry delay and persistence until any return

For an actual trajectory starting at n>=2L, every state up to a chosen
S occurrence has at least L full radial pairs. If its first entry took
three or more steps, the last three prefix edges would contradict (3),
because the state immediately before first entry would have to equal S.
Thus first entry occurs at a time j<=2 whenever there is any entry.

Once S has occurred, a departure followed by reentry is impossible.
Choose the first reentry after a departure. An excursion of length at
least three contradicts (3). For a two-edge excursion S->Y->S, prepend
the stationary self-edge S->S to obtain S->S->Y->S. Equation (3) forces
Y=S, so this is not a departure. A one-edge reentry has no intervening
departure. Hence S persists throughout the interval between first entry
and any later S occurrence. This shorter argument was identified during
independent review; it uses only (3) and the stationary self-edge.

These are consequences of actual trajectories supplying necessary
paths. They do not identify every accepted necessary path with an
actual trajectory.

## 6. Strong induction on the initial retained width

The exact stationary padding identity from
[the auxiliary stationary-ray theorem](auxiliary-stationary-rays.md)
transports a literal residual center by Q whenever its surrounding S
block persists. If the inner first addition overflows, the final
outside pair changes by one, so the surrounding block no longer equals
S. Thus persistence of the block guarantees that each transported
inner Q map is defined.

For n<2L, Section 4 gives depth zero at all times. Suppose n>=2L and
a defined iterate has depth k>=1. Let j<=2 be first S entry, with j=0
if the initial source already has S. The literal center at that time
has width

    n'=n+j-2L <= n-(2L-2) < n.                        (9)

By Section 5, S persists until the chosen target. Padding therefore
identifies the residual evolution with an actual Q trajectory whose
final depth is k-1. Induction and the monotonicity of B_b give

    k-1 <= B_b(n') <= B_b(n-(2L-2)).

For n>=2L, formula (2) satisfies

    B_b(n)=1+B_b(n-(2L-2)),                           (10)

so k<=B_b(n). This proves (1) for every finite initial width and every
defined time. L>=2 in the stated class, so the decrease 2L-2 is
positive. One can also see that a root-return cycle of length one is
impossible: its multiplier -2 would fix w_root, forcing 2b+7 to divide
15, which does not occur for b>5.

An exact growth return Q^(2Lq)(C)=S^q[C'] preserves residual width.
Repeated returns lift through the same conditional padding identity,
so a sequence with block counts q_1,...,q_r produces at least their
sum in S-depth. Equation (1) bounds that sum for a fixed initial width.
A directed cycle of such returns could be repeated beyond the bound;
therefore none exists. No assertion that every infinite Q orbit must
accumulate S blocks is used or proved.

## 7. Approaches that do not establish this result

The earlier one-step boundary proof excludes a width-(2L-1) source
whose immediate output is S by a parity contradiction. Replacing S
by H in that argument without tracking the intermediate words is
invalid: the one-step output formula need not hold for all H words.
Base 51, outside the current congruence class, has a genuine short
source that reaches S later and demonstrates why first-step boundary
emptiness alone is insufficient.

Likewise Pre^d(S)=Pre^2(S) alone concerns necessary fixed-length
prefixes. It does not supply an input prefix of length L for a source
with only L-1 pairs and one center digit. The reflection embedding is
the missing bridge. Doubling the middle digit as a numerical guess
without reflecting (a,d) to (d,a) and (e,f) to (f,e) would omit the
actual central carry equations.

The simpler claim that every H word is even is false. In base 173,
t=43, choose only the critical pulse at phase 54 in the frozen
[pulse construction](odd-rigid-depth-pulses.md). The resulting complete
necessary chain X->P->S has
sum_i X_i odd: its input formula gives

    sum_i (X_i-S_i)=t*sum_i h_(i+1)+2t*sum_i(d_i+f_i-1),

and a single signed pulse makes the first term odd. The certificate
retains the entire word X, pulse P, and outer carry row; the independent
checker verifies both necessary edges. No finite-center realization
is claimed for this counterexample. The successful parity proof first
uses the actual-image embedding and (3) to restrict Y from H to Pre(S).

No universal termination bound for small residual centers is needed.
Their inability to reach S follows from (8), regardless of their Q
lifetimes. The bound concerns stationary S growth and leaves other
possible infinite structures open.

## 8. Verification and preservation

The new package reconstructs exact complete languages and exact finite
boundary closures in all 390 favorable bases through 2001. There are
338 noncritical and 52 critical bases. Every width-(2L-1) boundary is
empty. The certificate saves 374,170 canonical language nodes across
these controls, including S, Pre(S), H, Pre(H), and both avoiding
layers. The exact control ranks are one in the 338 noncritical bases
and two in the 52 critical bases; the uniform theorem only needs the
upper bound two.

The independent checker rebuilds every saved language using the frozen
independent sum/difference implementation of the raw columns, whereas
the producer solves directly for twice the input pair sum. It uses
subtracted carry equations for each center, whereas the producer uses
divmod. Thus the empty boundary flag is checked by complete language
reconstruction, not trusted as a certificate annotation.

All 16 symbolic center carry cases are checked as affine identities
with no upper bound on b or the middle digit. Separate exhaustive
local controls cover every carry state and center digit in bases
2 through 13: 13,088 attempted closures and 3,272 legal embeddings.
These finite controls support implementation verification; the uniform
proofs are Sections 3-6 and the explicitly linked frozen theorems.

The focused tests additionally compare both finite-preimage engines
with literal arithmetic in bases three and five at source widths
zero through five, including both source parities. Corruption checks
reject wrong reflected carries, altered language edges, a nonempty
boundary substituted for the empty one, a reduced threshold, and
claims promoting the theorem or counterexample to stronger scope.

```sh
python3 scripts/certify_odd_finite_entry.py
python3 scripts/validate_odd_finite_entry.py
python3 -m unittest tests.test_odd_finite_entry
```

The [certificate](../results/odd_finite_entry_certificate.json.gz) and
[independent validation report](../results/odd_finite_entry_validation.json)
retain the exact controls and their bindings. All files in this package
are new. The frozen
predecessor is results/ancestry_checkpoint_verification.json, SHA-256
0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed.
All 3,292 non-overview bindings are preserved.
