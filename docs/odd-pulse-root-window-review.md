# Independent review of the signed-root window arguments

## Review conclusion and scope

The two main results in [the root-window note](odd-pulse-root-window.md)
are mathematically supported by its displayed formulas and the frozen raw
column lemmas:

* Every raw path surviving the preceding column and an even signed-root
  column requires root memory of absolute value at least m-6. This
  requirement includes arbitrary earlier ordinary and exceptional outer
  boundary contacts.
* There are arbitrarily long two-sided local raw paths around odd signed
  roots on qualifying members of N=6661^k. These paths satisfy the common
  memory class modulo four and the stated absolute linear memory bounds.
  Their reachability from the critical pulse seed is not established.

The implementation in
[`lychrelf/odd_pulse_root_window.py`](../lychrelf/odd_pulse_root_window.py)
agrees with the formulas. This review also checks the parity, numerical
margin, and reset composition in
[the infinite-family extinction theorem](odd-pulse-family-extinction.md).
That composition proves extinction for N=1781^k with k=1 modulo four;
it does not prove extinction for every qualifying odd base.

One wording distinction matters for the odd local construction: absolute
memory bounds are weaker than the centered pathwise condition
`s_t=s_t^0+4Z_t`, with `|Z_t|<=floor((t-2)/3)`. The construction does not
compute the seed-determined formal memory s_t^0 at its selected enormous
visits, and does not verify this centered condition. It therefore does
not exclude proofs retaining that additional information. No claim of
critical-seed reachability follows from the local paths.

## 1. The even barrier uses raw necessity after boundaries

At a positive even root visit, the preceding outputs are 0 and m and the
root-column outputs are 3m-1 and 4m-1. The source normalized value may be
any legal value in [-1,2m+1]. The frozen necessary raw law exchanges the
two exceptional differences -1 and 2m+1 and leaves every other legal
difference unchanged.

For the preceding column, `y-rho<=m+1`. A target -1 would require the
unattainable difference 2m+1. The possible root targets are consequently
contained in

    {0,...,m+1} union {2m+1}.

For a root target in the integer interval, the smaller next difference
is 3m-1-rho. Its legality requires rho>=m-2. The larger output cannot
rescue a value rejected for exceeding the maximum legal difference.
Thus a survivor through both columns necessarily has

    rho in {m-2,m-1,m,m+1,2m+1}.

This is an overapproximation, so additional raw carry restrictions only
strengthen the conclusion. In particular no equality between scalar and
raw existence is assumed after an earlier boundary.

At the root r=1 the pathwise lift gives `s=2rho-2-h*m`, with h odd.
The five numerators are 2m-6, 2m-4, 2m-2, 2m, and 4m. Their distances
to the odd multiples of m are m-6, m-4, m-2, m, and m, respectively.
The required lower bound follows for m>=27. Complementation sends
`(rho,r,s,h)` to `(2m-rho,2m-r,-s,-h)` and preserves the absolute bound.

The timing inequalities are also correctly strict. For integer phases,

    6t-11<m-6 iff 6t<=m+4,
    2t-3<m-6 iff 2t<=m-4.

The second inequality is restricted to histories without exceptional
switches. The first permits all earlier boundary histories. A survivor
after the root column would have a root-layer memory meeting both the
upper and lower bounds, so contradiction proves emptiness at t+1.

## 2. The backward table gives exact states and compatible raw edges

For backward depth j=6q+r, write z_r, h_r, s_r, and beta_r for the six
entries in the root-window note. Since the z_r form an inverse -2 orbit
modulo 21,

    a_j=(z_r*2^(j+1)-5*(-1)^j)/21

is an integer. The condition m=3 modulo 2^H implies
`N=4m+9=21 modulo 2^(H+2)`. Hence

    w_(-j)=(a_j*N+5*(-1)^j)/2^(j+1)

is an integer for every j<=H. These are exact representatives of
`(5/2)*(-2)^(-j)` modulo N, rather than approximate real coordinates.

An explicit expansion helps audit the class bounds. The coefficient of
m in r_(-j), before its decaying correction, is

    10/21,16/21,34/21,4/21,40/21,22/21.

Subtract `(-1)^j*10/(21*2^j)` from that coefficient. The remaining
constant is, respectively,

    -3/7,-2/7,8/7,-11/7,9/7,-1/7,

plus `(-1)^j*10/(7*2^j)`. Its absolute value is less than three.
The exceptional first two depths give exactly r_0=1 and r_(-1)=m-1.
At every later depth the class margins are positive under
`m>=64H+256`, including the narrow B margin m/21-3. This verifies that
the modular coordinates decode to the claimed legal carry classes.

Adding h_r/2 to the coefficient gives the six leading coefficients

    41/42,53/42,47/42,71/42,59/42,23/42.

After the same decaying correction, these lie in [1/2,7/4]. Together
with `|s_(-j)|<=2j+1`, this proves the stated strict interior margins
for rho. Integrality follows from the displayed odd memories and heights
and the odd parameter m.

The selected outputs also join correctly across six-block boundaries.
At backward depth j the global phase parity is odd-j. The six height
updates, indexed by r=0,...,5, give

    -1,1,1,-1,3,-1.

These are exactly the heights at depth j-1. The memory update is
`s'=-s+2epsilon`; at r=0 it uses q-1 for the target block. For example,
at j=6q the source memory is -1-4q and its successor at j-1 has memory
1+4q, with epsilon=0. Thus the four-unit drift is consistent at the
only block transition where overlooking q would matter.

The coordinate, height, and memory identities imply the exact scalar
sum law for each selected output. Every selected source and target is
strictly interior. The frozen interior-fiber lemma then lifts each
edge from every legal source fiber, allowing successive choices to
compose into one raw path. This last property is essential: separate
existence of unrelated raw edges would not prove a path.

## 3. The forward path, memory class, and family placement

At an odd positive root, rho_0=(m+1)/2 and rho_1=(m-5)/2 sum to the
required output m-2. Substitution of the two parity formulas for later
rho verifies the remaining output identities. The condition
`m>=20*2^W+64W+256` implies `5*2^(W-1)<=m/8`, providing the claimed
interior margins. The forward and backward formulas have the same
root memory -1, height 1, and normalized value, so they join exactly.

The common pathwise memory classes are

    s=-1+2d modulo four at even absolute relative phase,
    s=3-2c modulo four at odd absolute relative phase.

Here the local root has odd relative phase, so an odd local offset is
an even global phase. The construction satisfies these classes. This
modulo-four check does not determine the integer memory selected by
the preceding critical-seed history.

The small p=6661 certificate proves order 2220 modulo p. Its nonzero
first lifting coefficient gives order `2220*p^(k-1)` modulo p^k.
The generated subgroup contains all principal units, so the logarithm
of 3/5 lifts from exponent 1560 and remains zero modulo four. Critical
A therefore has original root phase e-1=3 modulo four. The half-period
is even, so both signed-root visits relative to either critical site
are odd. Choosing the chronologically first critical site and
complementing it if necessary does not change that parity.

The inequality `5^2220 != 1 modulo p` excludes 5 from the signed
powers of two. Together with the imported stationary classification,
this proves positivity and legality of the reference cycle. The two
critical coordinates are opposite units and are the only critical
states permitted by that classification.

Since `v2(p^a-1)=2+v2(a)`, powers of p exhaust the units congruent to
one modulo four at each dyadic modulus. Consequently
`p^k=21 modulo 2^(W+2)` has one exponent class modulo 2^W. Reduction
modulo 16 gives k=1 modulo four, which also gives valuation two.
Arbitrarily large positive representatives of this class enforce all
size conditions without altering the required congruence.

The phase-room bound works in both directions. If a signed root and
a critical coordinate have directed distance h, clearing modular
denominators gives one of

    N divides 10*(-2)^h +/- 3,
    N divides 3*(-2)^h +/- 10.

Each integer is nonzero, and its absolute value is at most
`10*2^h+3`. Thus `N>10*2^(2W+3)+3` puts the mandatory visit more than
2W+3 phases from both critical ends. The radius-W window lies inside
the usable tail, and its local bound `|s|<=2|offset|+1` fits within
`2*(t+offset)-3` at every selected phase. No logarithmic lower bound
for the full two-sided window follows from this existence argument;
the note correctly restricts that quantitative statement to the
forward construction.

## 4. Composition for the 1781 family

For N=1781^k with k=1 modulo four, the frozen arithmetic proof gives

    u=1781^(k-1), P=102u, m=(1781u-9)/4,
    e=1 modulo four, i_A=e-1=0 modulo four.

The second critical phase differs by P=2 modulo four. Both critical
phases are even, as are the original signed-root phases 0 and P.
Thus relative signed-root phases are even regardless of which labelled
critical site occurs first. This checks the potential A/D ordering pitfall.

The strengthened cocycle bound uses the low second carry to constrain
exceptional switches. Direct substitution verifies all 16 inequalities
of its eight-state potential. Starting at phase four with Z=0 gives
`|Z_t|<=floor((t-2)/3)`, and therefore

    |s_t|<=F(t)=2t-3+4*floor((t-2)/3).

This upper bound applies through arbitrary earlier endpoints. The
compulsory root lies at `7<=t<=P-4`, entirely inside the same interval
of validity. Since F is increasing,

    F(t)<=F(P-4)=340u-19,
    (m-6)-F(P-4)=(421u+43)/4>=116.

This contradicts the reviewed even-root lower bound for every positive
u in the family. The result is emptiness at `t+1<=P-3=J-1`, where
J=P-2 is relative. The corresponding absolute boundary is i2-2.
Confusing these two definitions of J would give an incorrect reset index;
the family theorem keeps them separate.

The frozen three-history reduction leaves only the isolated first-site
length-one pulse as a possible failure of the third normalized reset.
The present result empties its entire incoming superset, which suffices
without equality to the root-reachable seed. The stationary sector
resets by the prior two-row theorem, and the first-site length-two
sector already dies before the boundary. All three normalized rows
therefore equal the reference at i2-2.

The second-site word P_(0,1) agrees with the stationary word up to that
boundary. The frozen seven-column calculation accepts all 4096 triples
with the reset normalized value and arbitrary carry bits, and empties
them. It follows that `Pre^3(P_(0,1))` is empty in the complete necessary
L-pair inverse-prefix relation. Combining the older selection exclusions
rules out fourth avoiding chains in that relation for this family.
This does not assert an unrestricted all-width entry theorem or an
ordinary reverse-and-add Lychrel number.

## 5. Verification performed

The seven focused root-window tests passed. They include literal raw
two-column controls, complete raw lifts of selected local paths, both
signs, the small prime/order certificate, and dyadic exponent classes.
An additional independent arithmetic check verified the six-block
identities through 36 backward depths, exact local windows of radii
6, 13, 24, and 40, their phase-dependent memory classes, and all 16
potential inequalities. These are bounded implementation checks; the
unbounded conclusions above use the explicit derivations.

No signed-root raw replay, broad base search, or inherited test suite
was rerun for this review. No frozen file was changed. The review
retains the distinction between actual seed paths, hypothetical local
raw paths, and formal reference cocycles after extinction.
