# An all-width stationary-growth bound at one valuation-two critical site

## 1. The result

Let b=2m+1>=51 be stationary-positive for the retained-width auxiliary map

    v=c+R_n(c),     Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Leading zeros are retained, and R_n reverses exactly n digits. Let S be
the stationary radial root word of L opposite-digit pairs. Assume its
root cycle has exactly one critical site and v2(b+5)=2. In particular,
m=3 modulo four and m is odd. The S-depth of a finite word is the number
of consecutive full copies of S at the outside of its radial sequence.

For every initial retained width n and every defined iterate, this note
proves

    S-depth >= d>=1  =>  n>=2L+(2L-3)(d-1).                 (1)

Equivalently, the depth is at most

    B(n)=max(0,1+floor((n-2L)/(2L-3))).                    (2)

No source with n<2L ever acquires S. The minimum initial width 2L is
attained at time zero by a legal finite realization of S. For n>=2L,
if S is ever reached, first entry occurs within three maps. S cannot
be lost and subsequently recovered. Every finite cycle of compatible
positive S-block growth returns is excluded, including mixed block counts.

The time-three bound is attained in the infinite dyadic subfamily
b=3*2^k-1, k=360j+9, j>=0. The previous actual center constructions give
first entry at time three at every width n>=2L+1 there. This does not
claim that time three is realized at width 2L in every eligible base,
or that the depth coefficient 2L-3 is optimal. It does not assert that
all Q trajectories enter S or terminate, or establish an ordinary
reverse-and-add Lychrel number. Two critical sites and other valuations
remain outside the theorem.

## 2. Frozen premises and a stronger four-edge formulation

The [single-critical depth theorem](odd-single-critical-depth.md) proves

    Pre^2(P2)=empty,       Pre^3(P1)=empty,                (3)

where Pre is the complete necessary length-L inverse-prefix relation,
with both exterior roots and unrestricted terminal carries. P1 and P2
are the nonstationary interval words of lengths one and two from the
[frozen interval classification](odd-interval-pulses.md). In every
complete chain W2->W1->S, that classification gives W1 in {S,P1,P2}.
The stationary self-edge S->S is a valid necessary path.

An immediate useful strengthening of the avoiding-language conclusion is

    W4->W3->W2->W1->S  =>  W1=S.                         (4)

Indeed W1=P1 would give a forbidden threefold predecessor in (3).
W1=P2 would already give a forbidden twofold predecessor, by taking the
last two incoming edges. There is no assumption that W4,W3,W2 avoid S.
This distinction matters when prepending stationary self-edges and when
using a reflected short source.

Every actual map starting with at least 2L digits supplies a complete
necessary L-pair edge. Thus (4) also proves that actual first entry from
such a width takes at most three maps, whenever entry occurs. Necessary
paths are used only to exclude actual trajectories; they are not
presumed to have finite centers.

## 3. Why S cannot be lost and then recovered

Suppose a necessary path leaves S and later returns. Choose its first
return after the departure, and call its last nonstationary word P.
The last two edges form X->P->S, so P=P1 or P2. There is a necessary
path from S to P. If it has fewer than three edges for P1, or fewer than
two for P2, prepend enough copies of S->S. Then take the final required
number of edges. This contradicts (3).

Consequently a necessary S departure followed by recovery is impossible.
For actual trajectories after any S occurrence, all subsequent widths
supply L pairs, so the same statement applies. S persists throughout
the interval between its first occurrence and any chosen later occurrence.

The proof uses the full predecessor emptiness in (3), not merely emptiness
of a language whose sources are required to avoid S. The latter alone
would not justify the stationary self-edges.

## 4. The reflected short-source edge

A source of width 2L-1 has L-1 radial pairs and one middle digit z. After
its actual outer columns, let its carry state be (a,d,e,f,p). Its central
first and second digits satisfy

    u=2z+a-bd,     low=2u+e-bf,
    0<=z,u,low,p<b.

The last output radial pair is low+p. Replace the source middle digit
by a synthetic pair sum x=2z and append the necessary target carry state

    (A,D,E,F,p')=(d,a,f,e,low).                           (5)

Both first digits in this synthetic raw column equal u, and both second
digits equal low. Since 0<=2z<=2b-2, it is a legal necessary pair edge
with the correct output. This is the exact reflection embedding from
[the finite-entry proof](odd-finite-entry.md). Both carry pairs are
reflected; doubling the middle digit without (5) would not establish it.

Thus every actual first map from width 2L-1 to the full width-2L word Y
supplies a complete necessary edge X*->Y. X* is a synthetic radial word;
no finite realization or further central closure of X* is asserted.

For a useful consistency check, X* differs from S: its final pair 2z is
even, whereas the last stationary symbol is m, which is odd. The latter
follows from the last reference C(k=m) before the root A(k=1). The proof
below does not need this check because (4) handles every X*.

## 5. Excluding all four possible short-source entry times

Suppose a width-(2L-1) source eventually reaches S. Its first image Y
has width 2L; the conditional entry bound then gives a first S entry at
one of times 1,2,3,4 from the short source. Each horizon must be covered.

For times one and two, Y belongs to Pre(S). At time one this uses the
stationary self-edge. The [universal short-boundary lemma](odd-interval-centers.md),
Section 3, states

    finite Pre_(2L-1)(Pre(S))=empty.                      (6)

For clarity, its reason is a parity contradiction. Reflection supplies
X*->Y->S. The interval classification makes Y an interval word, whose
sum of radial symbols is even: its height contributions telescope in
pairs. In an odd base a full width-2L realization of Y is therefore
even, while every actual Q output v+R_n(v)+1 is odd. This proves (6)
for every stationary-positive odd base b>5, including the present class.

For time four, reflection supplies a complete four-edge necessary chain
ending in S. By (4), the preceding actual word already has S, contradicting
first entry at time four. No restriction on X* is needed.

For time three write the reflected chain as

    X* -> Y -> Z -> S.

Here Z is nonstationary, hence Z=P1 or P2. If Z=P2, the first two edges
are a forbidden twofold predecessor in (3). If Z=P1, consider the actual
map from Y, whose exact width is 2L, to the P1-prefixed next word. The
[terminal parity identity](odd-interval-centers.md), Section 2, applies
to every complete necessary path into an interval word. For P1 it gives

    a_L+d_L = m*1 = 1 modulo two.                        (7)

However, Y has no remaining center after L pairs. Its actual first
addition must close there, requiring a_L=d_L, whose sum is even. This
contradicts (7). The parity identity is not limited to the canonical
constructive path, and no terminal carry has been discarded arbitrarily.

All four horizons are impossible. Therefore no width-(2L-1) source ever
acquires S. A smaller source that eventually reaches S must cross this
width, because each defined Q map adds one digit and fewer than 2L
digits cannot contain L pairs. It too is impossible. Hence every n<2L
has zero S-depth at every defined time.

The threshold 2L is attained at time zero: split each stationary pair
s into low digit min(s,b-1) and high digit s-min(s,b-1). Every split is
legal. No claim of a positive-time witness at this width is required.

## 6. Strong induction on initial width

The exact stationary padding identity is proved in
[the auxiliary stationary-ray theorem](auxiliary-stationary-rays.md).
While an outside S block persists, its literal residual center evolves
by actual Q maps. An inner first-addition overflow changes the last
outside pair, so persistence ensures the relevant inner maps are defined.
This is a statement about compatible actual centers, not just prefixes.

Choose an iterate with S-depth d>=1 from initial width n. Section 5 gives
n>=2L. Let j<=3 be the first S entry, allowing j=0. By Section 3, S
persists until the chosen iterate. Strip this block at first entry. The
actual residual trajectory starts with width

    n'=n+j-2L <= n-(2L-3) < n.                           (8)

Here L>=2; a stationary root cycle of length one would require 2b+7 to
divide 15, impossible for b>=51. If d>=2, the residual trajectory ends
with depth d-1. Strong induction on initial width gives

    n' >= 2L+(2L-3)(d-2).

Combining with (8) proves (1). For d=1 the short-width threshold already
suffices. This induction covers all initial widths and all defined times,
including empty centers and time zero. No lifetime bound for arbitrary
small Q centers is assumed.

A positive q-block growth return has the exact radial form
Q^(2Lq)(C)=S^q[C'], with retained residual width unchanged. A compatible
cycle of such returns can be repeated under the same padding identity,
accumulating their positive block counts. Equation (1) bounds that sum
for one fixed initial width, excluding every such cycle. Other growth
words and nonstationary infinite trajectories are not classified here.

## 7. Complete finite controls and approaches that were insufficient

The certificate checks the short-source conclusion independently in
these eleven eligible bases:

    447,735,767,1007,1047,1511,1535,1671,1695,1911,3071.

The first ten are every single-critical valuation-two positive base
through 2001. For each base and each t=1,2,3,4, construct the complete
radial language of width 2L-1+t with outside S and unrestricted remaining
center. Every additional pair ranges over 0..2b-2 and every odd middle
digit over 0..b-1. Pull that whole language back through t exact finite
Q maps. All 44 source languages are empty. The certificate saves every
root and complete canonical language DAG; its 110 finite pullbacks are
reconstructed by the frozen independent sum/difference and central
closure implementation. This finite census checks the implementation;
Sections 2-6 prove the unbounded base and width claims.

Simply pulling back the complete necessary basin once is insufficient.
The frozen base-1535 calculation has a nonempty width-719 preimage of
that basin, even though no actual width-719 source ever reaches S. A
necessary completion can fail at a later central boundary. The present
argument retains actual temporal compatibility and covers all four
horizons; it does not label every necessary basin word realizable.

Likewise, the three-step entry bound by itself would leave a fourth
horizon from width 2L-1. The first successor only then reaches width
2L. Reflection and (4) close this gap. Treating every third-step
intermediate as P1 without excluding P2 would leave another gap; (3)
and the terminal parity identity handle the two cases separately.

The previously constructed time-three sources at every positive center
length supply sharpness in the stated infinite dyadic subfamily. The
base-767 requirement of one extra center digit illustrates why the
all-width threshold is not automatically a time-three minimum-width
claim for every base.

## 8. Reproduction, review, and preservation

```sh
python3 -B scripts/certify_odd_single_critical_growth.py
python3 -B scripts/validate_odd_single_critical_growth.py
python3 -B -m unittest tests.test_odd_single_critical_growth -v
```

The unbounded deduction is written mathematics, independently reviewed;
it is not a proof-assistant formalization or an extrapolation from finite
control bases. The checker imports no new producer arithmetic. Tests
reject missing horizons, incomplete targets, false source emptiness,
incorrect widths and stationary references, and unsupported scope or
sharpness claims.

The frozen predecessor is results/periodic_checkpoint_verification.json,
SHA-256 d0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f.
All 3,544 non-overview bindings are preserved. This package creates only
new files and binds the frozen predecessor, mathematical premises,
implementations, controls, tests, and this derivation.
