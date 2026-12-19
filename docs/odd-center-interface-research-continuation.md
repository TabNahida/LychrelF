# Exact finite center interfaces and their temporal limits

## Progress from the exterior-provenance checkpoint

The preceding [continuation](odd-exterior-provenance-research-continuation.md)
left actual center carries as the missing information in a finite
exterior window. This continuation supplies their exact spatial
interface and classifies it. It also derives a necessary-and-sufficient
test for whether the last pair of a stationary prefix survives one
map. Uniform counterexamples prove that the interface cannot simply
be iterated as an autonomous state in time.

All results concern the retained-width auxiliary map

    v=x+R_n(x)<b^n, Q_b(x,n)=(v+R_n(v)+1,n+1).

They do not provide an ordinary Lychrel number, prove arbitrary Q
termination, or resolve universal stationary center-return acyclicity.
The earlier five-pair observation at specific entry horizons remains
open outside its certified finite census.

## 1. A complete interface for arbitrary inner words

For any center C of width w, B=b^w, and incoming bits alpha,beta, put

    epsilon_alpha,V_alpha = divmod(C+R_w(C)+alpha,B),
    eta_alpha,beta = floor((V_alpha+R_w(V_alpha)+beta)/B).

The six-bit table Phi=(epsilon0,eta00,eta01,epsilon1,eta10,eta11)
retains the actual coupling between both additions. An inner first-sum
overflow is recorded even when a surrounding word's Q is defined.
The empty center has Phi=001101, not the table of a single zero digit.

Wrapping a radial pair of sum A acts exactly on this table, independent
of its digit split. The [composition proof and implementation](center-carry-summary.md)
cover every integer base b>=2 and every center width. Suffix tables
then determine one exact Q output exterior: p prescribed source pairs
plus the actual remaining-center table determine p output pairs, with
no neutral-run guard. The algorithm explicitly accounts for the new
high digit and the shift in radial pairing when width increases.

The [complete odd-base classification](inner-carry-summary-monoid.md)
has eleven tables over all positive even widths. Over all odd widths
there are eleven for b=1 modulo4 and thirteen for b=3 modulo4. Including
the empty center, the full unions have twelve and sixteen tables.
Uniform short-word recipes prove attainability, including the small
bases, and the nine symbolic wrapper actions prove closure.

These actions generate exactly twenty transformations of the full
table set, each represented by at most three actual radial pairs.
An arbitrary nonempty run of neutral pairs acts like one such pair.
This compression preserves carry responses, not emitted digits,
retained width, or the future orbit after replacing a wrapper.
For the narrower observation consisting only of Q definedness and its
final carry, the exact minimal quotient instead has three states and
six transformations. No sixteen-state minimality is claimed for that
narrower observation.

## 2. Exact retention at every stationary cut

Let a finite word start with p>=1 pairs of the repeated positive odd-base
stationary root S. At the inner cut, write its stationary raw state as
(a,c,d,e,h). Let U* be the first-sum radial sum at the last prescribed
pair, and let Phi summarize the remaining actual center.

The first p-1 output pairs persist by the frozen buffer theorem. The
new [boundary criterion](center-carry-summary.md) says that all p
persist if and only if

    epsilon_a=c,
    and, only at a critical phase U*=b-1, eta_a,d=e.

At ordinary phases a single actual first carry settles the question.
At a critical phase the corresponding second carry is also necessary.
The proof compares the last output pair with the stationary value and
shows that an incorrect first carry cannot be canceled by a change in
the second carry. It uses the carry-strength statement of the earlier
buffer proof, not just its conclusion about matching pair sums.

After a whole stationary block the condition reduces to epsilon0=0,
recovering the established exact padding domain. At intermediate cuts
it provides a new exact decision boundary. It does not yet restrict the
summary states actually attained by a K3 or K4 center at a return time.

The checker covers all phases and realizable tables in 95 positive odd
bases, with 101380 comparisons, including 356 critical-phase cases.
Another 500 complete words, including repeated periods and realizers
of every table, are reconstructed using the older integer Q engine.
The universal conclusion comes from the written proof, separately
audited in the [interface review](center-carry-summary-review.md).

## 3. Why exact spatial compression is not a temporal recurrence

The full six-bit table already fails as a time state at width one.
For b=16t+3, t>=1, the centers 0 and 2t both have Phi=000000, but
their defined Q images have different tables. A stronger theorem in the
[review](center-carry-summary-review.md) rules out adding any fixed
number of exterior pairs to repair this generic failure.

For every radius p>=1 let A=8t+2 and use low-first words

    X_c=[0^p,c,A^p], c in {0,2t}.

They have the same width, the same literal outside p digit pairs,
and the same center table. Both images are exactly

    Q(X_c)=[2^p,4c+1,1,2^(p-1),1].

Their outside p digit pairs still agree. After those pairs are removed,
the remaining centers [1,1] and [8t+1,1] have different tables 000000
and 011011. Thus even width plus exact outside digits plus the full
remaining-center interface does not determine the next such state.
This holds in the valuation-three base class itself. These constructed
words are not asserted to lie on a particular short-kernel trajectory.

The [actual-trace investigation](valthree-carry-summary-collisions.md)
locates the same information loss in the two known base-515 transient
examples. Immediately before they gain a fifth stationary pair,
K4(225) at time153 and K4(147) at time161 have identical first-defect
sum217, both relevant center tables, and every local carry coordinate.
Both repair that defect, but the next exposed sums are621 and441.
Their successor center tables differ as well. A separate canonical
equal-width pair removes width as an explanation for generic failure.

The distinction between two cuts is essential: the table of the center
including the defective pair can even lose information about its next
repair. The table after stripping that pair supplies the exact exterior
interface, but still cannot determine the newly exposed center. The
investigation checks 482 actual Q maps and all30246 radial-cut tables
by independent integer arithmetic. It reports observations from those
two traces, not a new graph census or a classification of all orbits.

## 4. Validation and preserved evidence

The implementation passes six targeted unit tests. A distinct reviewer
checks 21400 complete retained words at63640 cuts,500 additional long
or large-base controls, and527 pairs of parameters for the all-radius
counterexample, including very large parameters. The classifier's own
integer controls separately check2060 centers,37548 wrapped words,
138688 numerical-versus-symbolic actions, and1568 attainment recipes.
Its parameter-free finite algebra checks the complete state sets and
twenty normal forms; finite base samples do not replace the explicit
all-parameter threshold proof.

The root independently implements the spatial API, audits the classifier
derivation and attainability recipes, derives the stationary boundary
criterion, and checks it against both the API and older integer engine.
A separate reviewer audits the criterion's use of the frozen carry
lemma, including the exceptional critical phases and the p=1 boundary.
The trace analysis has an independent literal-carry and integer checker.

The [integration checkpoint](../results/odd_center_interface_continuation_verification.json)
preserves2421 direct non-overview hash bindings from the preceding
checkpoint. Only README and the experiment log are updated among older
files. Historical tests and large products are not replayed; the new
evidence is bound separately.

The next mathematical requirement is a property of actual short-kernel
center evolution at the specified phases or return times. A generic
finite-window state is now excluded even after adding exact current
carry provenance. A set-valued successor interface or a restricted
kernel-language invariant remains possible, but neither is supplied
by the finite spatial classification alone. The broader research goal
remains active.
