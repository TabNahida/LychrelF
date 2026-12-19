# Exact backward languages for nonbinary plateaus

## Results and scope

For every base b >= 3, the actual last-digit-one core plateau admits an
exact inverse-language construction on opposite digit sums. Every fixed
finite first-exit time is a regular language, with no width bound. The
construction retains the operation domains, both terminal carry choices,
and an explicit finite center. It applies to fixed-width compressed cores;
it is not an identification with ordinary canonical reverse-and-add.

A six-state detector, with the same transition rules in every base, tests
whether an unrestricted addition F_0 produces a word that fails the next
Z_1 continuation. Its center rule depends on the parity of b. Inverting
one nongrowing Z_1 therefore gives a first-exit NFA with at most 21 states,
independent of both base and word width. We do not claim the resulting
minimal DFA has uniformly 10 or 17 states on the basis of finite examples.

There is also an explicit all-base counterfamily: two words can agree on
arbitrarily many outer digit pairs, both complete a plateau map, and have
opposite decisions on the next map. Consequently no fixed boundary width
can decide this event, even with the current continuation already known.
This obstruction concerns unrestricted compressed inputs, not the image
of an arbitrarily long predecessor history or the particular seed `021`.

No infinite plateau, new ordinary Lychrel number, or literature novelty
is asserted. The base-1634 `021` trajectory cap remains 8190 maps.

## 1. Physical operations and exact quotient

Write W=bV+1, retaining the width m of V. The proved
[compression identity](one-digit-plateaus.md) gives

    H = V + R_m(V) + 1,
    P_b(V) = H + R_m(H), at width m+1, provided H < b^m.

Thus P_b=Z_1 F_0, with operations executed in written order. Here Z_alpha
adds a word to its fixed-width reversal and alpha, requiring terminal
carry zero and retaining the width. F_alpha performs the same addition
without a carry restriction and retains one new high digit, even if zero.
Failure of Z_1 is exit from this plateau, not termination of the ordinary
trajectory or failure of the full raw core map.

Encode a width-m word by its outside-in pair sums s_i in [0,2b-2], followed
by one explicit center: epsilon for even width or tau_x for a central
digit x. The implementation numbers these symbols as s, 2b-1, and 2b+x.
The alphabet size is 3b. This is a quotient rather than a bijection.
Every encoding is realizable: choose low=min(s,b-1), high=s-low for each
pair. The whole addition output is determined by the pair sums and the
center, since every original addition column uses exactly one such sum.
Consequently all representatives of an encoding have the same output.

Let U be the language where the next Z_1 fails. Scan pair sums from outside.
A sum below b-1 rejects; a sum above b-1 accepts every valid remaining tail;
a sum equal to b-1 continues. An all-critical even word belongs to U, and
an odd center accepts exactly when 2x >= b-1. This includes the empty word.
The increment is essential in the equality case.

## 2. Exact partial preimage construction

A product state is (q,c,d,k): target-DFA state, incoming low carry, outgoing
high carry, and a pending high output digit. The two carries are bits.
For input pair sum s, enumerate the inward high carry d' in {0,1} and set

    c', lo = divmod(s+c,b),
    hi = s+d'-b*d, with 0 <= hi < b.

For Z, emit output pair sum lo+hi and retain k=0. For F, emit lo+k and
retain k'=hi. This one-digit memory aligns the growing high end; omitting
it would compare the wrong opposite pairs.

Initially c=alpha. For Z, d=k=0. For F, enumerate d in {0,1} and set k=d.
At a remaining center of width r in {0,1} and value x (x=0 when r=0),
require

    floor((2x+c)/b^r) = d.

Keep (2x+c) modulo b^r, append k for F, and feed the resulting zero-, one-,
or two-digit encoding into the target automaton. This checks equality of
the two inward carries at the actual finite center. A two-digit output is
one pair-sum symbol followed by epsilon; it is not a single center digit.

These are the original column equations read in reverse. Every accepted
path reconstructs a legal whole addition, and every legal addition gives
such a path. Nondeterministic carry choices introduce no relaxation once
the center is checked. Subset construction and minimization preserve this
exact language. Composition must be inverted in reverse order: F_0 first,
then Z_1. Therefore E_0=U and E_(j+1)=Pre_Z1(Pre_F0(E_j)) accept exactly j+1
successful plateau continuations followed by exit on the next attempt.
This proves regularity for every fixed finite j; it is not a uniform
finite-state model for an infinite orbit.

## 3. The universal six-state intermediate detector

Let A=b-1 and M=2b-2. The states B,C,D,E,T,Accept have the following rules.
An omitted transition rejects. T accepts any valid finite tail.

| State | Pair 0 | Pair A | Pair M | Other positive pair | Accepted centers |
| --- | --- | --- | --- | --- | --- |
| B (start) | reject | C | D | reject | tau_(b-1); also tau_((b-1)/2) if b is odd |
| C | B | T | T | T | epsilon and every tau_x |
| D | B | E | T | T | epsilon and every tau_x |
| E | reject | reject | D | reject | tau_(b-1) |
| T | T | T | T | T | epsilon and every tau_x |
| Accept | reject | reject | reject | reject | none |

This recognizes F_0^{-1}(U). Here is a carry derivation, independent of
sampling bases. Let q=0 denote the undecided state of U and q=1 its state
that accepts every valid tail. The four nontrivial states correspond to
these sets of inverse configurations (q,c,d,k):

    B = {(0,0,0,0), (0,0,1,1)},
    C = {(0,0,0,A), (1,0,1,0)},
    D = {(0,1,0,b-2), (0,1,1,A)},
    E = {(0,1,1,0)}.

Substitution in the equations of Section 2 gives B --A--> C and
B --M--> D. Every other outer sum emits a sum below A, so rejects.
The zero transitions from C and D return exactly B. From D, sum A leaves
only E. From E, only M can emit a critical pair while satisfying its high
carry, and its two inward choices give exactly D.

For C with any positive sum, or D with a positive sum other than A, the
surviving configurations contain both possible inward high carries after
the emitted output has already exceeded A, or their union has the same
unrestricted-tail language. To check the only boundary case explicitly:
from C with s=A, the q=0 branch gives inward carry zero and emits 2A>A;
the q=1 branch gives inward carry one and already accepts the tail. For
1<=s<=b-2 both high-carry choices come from the d=0 configuration; for
b<=s<=M they come from d=1. For D the same two intervals emit a sum above
A. They therefore have exactly T's language, not merely a superset.

The center equations complete the proof. B's one-digit input has output
pair sum 2x-(b-1)floor(2x/b), which is at least A exactly for x=b-1 or,
when integral, x=A/2. Its empty center rejects. E's center requires high
carry one and its output sum reaches A only at x=b-1. C and D accept
all centers, including the empty one; their two configurations cover
both possible terminal carries. Accept has no outgoing transition.
Induction on the number of remaining input pairs proves the table.

For the following Z_1 preimage, q can only be one of B,C,D,E,T while
reading pairs. The pair-consuming product therefore has at most 5*2*2=20
states: no growing-memory digit is required. Add one accepting terminal
state, obtaining the asserted base-independent 21-state NFA bound.

## 4. An unbounded-lookahead counterfamily in every base

Put t=floor(b/2), choose any r>=0, and use pair sums

    (t-1), (b-1)^r

followed by center x. An explicit most-significant-first representative is

    V_x = 0^(r+1) x (b-1)^r (t-1), width 2r+3.

Compare x=0 and x=ceil(b/2). Their first r+1 actual outer digit pairs are
identical. The outer sum t-1<b-1 makes Z_1 defined for both.

The initial low carry is killed by that outer pair. Every inner critical
pair propagates zero until the center, where e=floor(2x/b). After the
center the high-side critical columns propagate e. Hence H=Z_1(V_x) has
outer pair sum 2t-1+e, inner pair sums M when e=0 and A when e=1, and
central digit 2x-be.

If b is even, x=0 gives outer sum A and then either a center or positive
inner sum: state B moves to C and accepts. Thus P_b(V_0) belongs to U.
For x=b/2, the outer sum is b, different from A and M for every even
b>=4, so B rejects: P_b(V_(b/2)) does not belong to U.

If b is odd, x=0 gives outer sum A-1 and rejects. For x=(b+1)/2, the
outer sum is A, every inner sum is A, and the center is 1. State C
accepts that center when r=0, and reaches T when r>=1. Thus the decisions
are reversed in odd bases. This includes b=3 without an exceptional case.

Given any proposed finite boundary radius, choose r large enough that
the two differing centers lie beyond the inspected boundary band. Both inputs complete
one plateau map, but only one completes a second. This proves the stated
obstruction. It does not invalidate methods that retain a finite-state
carry scan across the whole word or stronger predecessor restrictions.

## 5. Saved experiments, failed extrapolation, and reproduction

The certificate stores exact first-exit languages for delays 1,2,3 in
bases 3,4,5,6,10,14,26, and delay 1 in base 1634. These are whole-language
computations for each stated finite delay, not bounded-width enumeration.
For the selected bases, the delay-one minimized partial DFA has 10 states
in odd bases and 17 in even bases. The all-base result proved above is
the six-state intermediate detector and the 21-state NFA bound.

An exploratory run used the unchanged cap of 20,000 product/subset states.
Its first unfinished delay was 5 in bases 3,4,10,26; 6 in base 6; and 4
in base 14. Every preceding completed exit language was nonempty. The
base-10 failure was at the subset cap; the others were at the product
cap. These failures neither prove later nonemptiness nor rule out an
invariant. The committed certificate deliberately stores only the small
completed stages needed to demonstrate and independently audit the
method. The universal boundary family is proved algebraically above.

    python3 scripts/certify_plateau_backward_languages.py
    python3 scripts/validate_plateau_backward_languages.py
    python3 -m unittest tests.test_plateau_backward_languages -v

The capped diagnostic can be reproduced separately:

    python3 scripts/certify_plateau_backward_languages.py --explore

Its complete stage sizes and explicit incomplete statuses are saved in
[the probe record](../results/plateau_backward_language_probe.json).

The [independent validator](../scripts/validate_plateau_backward_languages.py)
rebuilds inverse edges by enumerating high output digits rather than
inward carries, compares complete NFA/DFA languages, and tests direct
fixed-width column arithmetic. It also rejects altered accepting states,
a changed center rule, and a forged boundary outcome. These finite
controls supplement the symbolic proof; they do not replace its
quantifiers over all bases and widths.
