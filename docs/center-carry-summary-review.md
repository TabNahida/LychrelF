# Exact spatial interfaces and an obstruction to every fixed-radius time state

The implementation in
[center_carry_summary.py](../lychrelf/center_carry_summary.py) passes an
independent mathematical and source review. Its six-bit interface exactly
determines one Q exterior, including arbitrarily long neutral runs and
empty centers. This note also proves a stronger temporal obstruction:
adding any fixed number of exact exterior pairs to the center interface
still does not produce a state that can be updated autonomously in time.

## 1. The six-bit interface and the exact wrapping rule

For a center C of retained width d, put B=b^d. For each incoming
first carry alpha in {0,1}, write

    C+R_d(C)+alpha=epsilon_alpha*B+V_alpha, 0<=V_alpha<B.

For each incoming second carry beta, define

    eta_(alpha,beta)=floor((V_alpha+R_d(V_alpha)+beta)/B).

The interface is ordered as

    Phi_C=(epsilon_0,eta_00,eta_01,epsilon_1,eta_10,eta_11).

All entries are bits. At width zero the two incoming carries pass
through, giving exactly (0,0,1,1,0,1). A one-digit center follows
directly by two divisions by b, as implemented by `digit_summary`.

Wrap a pair of sum a around C. For prescribed incoming alpha, set

    gamma=floor((a+alpha)/b), u=(a+alpha) mod b,
    epsilon'=floor((a+epsilon_gamma)/b),
    v=(a+epsilon_gamma) mod b.

The truncated first sum has exterior digits u,v and interior V_gamma.
For prescribed beta, its low second column gives

    delta=floor((u+v+beta)/b).

The exact second carry emerging from the center is eta_(gamma,delta),
so the wrapped high second carry is

    eta'=floor((u+v+eta_(gamma,delta))/b).

These equations recover every index and division in `wrap_summary`.
They use only the pair sum, not its digit split. The proof applies
to every integer base b>=2, every retained center width including zero,
and either incoming carry. An overflow in the first addition is kept
as interface information, rather than incorrectly discarding the
truncated first sum before its second-carry row is computed.

## 2. Exact exterior evaluation and implementation scope

Composing wrappers from inside outward supplies each suffix interface.
Starting the actual Q step with alpha=0 and beta=1, the same equations
give every low first carry, both first exterior digits, and both second
exterior digits. The whole interface's epsilon_0 decides definedness;
its eta_01 is the new highest retained digit. Thus the API's early
overflow return and `final_carry=whole[2]` are exact.

For output pair j>=1, the high partner is the second-addition high
digit indexed j-1 in the old exterior, because output width increases
by one. Pair zero instead uses the new final carry. This verifies the
module's shifted output-pair assembly. Its `high_digits` are explicitly
indexed by old positions; the last of them becomes part of the new
center when the same number of outer pairs is stripped.

The empty-prefix case is valid: the interface alone decides definedness
and final carry, while the returned digit lists and pair list are empty.
With an empty retained center and a complete radial description, the
returned low digits, reversed high digits, and final carry reconstruct
the whole output word. No doubled middle digit is introduced.

The API validates six integer bits but intentionally does not prove
that an arbitrary supplied table is realizable in the chosen base.
Exactness therefore requires the stated premise that the remaining
center actually has that interface. All six API tests respect it.
The finite classification and transformation-monoid census are separate
results; this review does not claim to reproduce that census.

## 3. A uniform temporal obstruction at every exterior radius

**Theorem.** Fix t>=1, b=16t+3, and any p>=1. There are two
retained words of equal width with the same p exterior digit pairs
and the same interface of the remaining center, whose Q images have
the same p exterior digit pairs but different remaining-center interfaces.
Thus neither radial pairs nor literal exterior digit pairs, combined
with width and the exact center interface, give an autonomous temporal
state at any fixed radius p.

Put A=8t+2 and, in least-significant-first order, use

    X_c=[0^p,c,A^p], c in {0,2t}, width 2p+1.

Their exterior digits agree exactly. Both width-one centers have

    Phi_0=Phi_(2t)=(0,0,0,0,0,0).

Indeed their largest possible first sum is 4t+1<b, and the largest
second sum is 8t+3<b. Neither incoming carry produces an overflow.

The actual first sum is [A^p,2c,A^p], without any carry. In the
second addition, each low exterior column has total 2A+1=b+2,
giving digit two and carry one. The central column gives 4c+1<b,
so its outgoing carry is zero. The first high exterior column then
has total 2A=b+1, giving digit one and carry one. The remaining
high columns give digit two, and the final retained carry is one.
Therefore both maps are defined and

    Q(X_c)=[2^p,4c+1,1,2^(p-1),1].                         (1)

The p output radial pairs are (3,4,...,4) in both cases; even their
literal exterior digits agree. Stripping those p pairs leaves exactly
the width-two centers

    D_0=[1,1], D_1=[8t+1,1].

For D_0, the first-sum digit sums are four or five, so all second
carries vanish for b>=19. Hence Phi_(D_0)=000000. For D_1, the
source pair sum is 8t+2=A. Both first sums fit, while their second
pair sums are 2A=b+1 and 2A+1=b+2. Both second carries are one
for either incoming beta. Thus

    Phi_(D_1)=(0,1,1,0,1,1), different from Phi_(D_0).      (2)

Equations (1)-(2) prove the theorem for unbounded t and p. This is
a counterexample inside the base class b=3 modulo 16 relevant to
valuation-three work, not just in an unrelated base.

Both sources have canonical initial width because their common high
exterior digit A is nonzero. The conclusion
does not depend on shortening an output or changing its center width.
The output retained center has width two in both cases.

## 4. Consequences and independent controls

The theorem does not contradict the exact one-step `exterior_q` API:
that API correctly returns the common output exterior and deliberately
does not return a successor-center interface. It proves that such an
interface cannot be added as a deterministic function of the current
compressed input. A valid temporal method must retain more interior
information, propagate a set of possible successor interfaces, or prove
extra restrictions for the actual kernel language under study.

No claim is made that X_c is a K3/K4 center on the particular root
trajectory. Thus a more specialized phase-sensitive kernel exclusion
remains possible. Exact spatial composition is useful for that work,
but finite spatial state count alone does not establish temporal closure.

The [independent checker](../scripts/review_center_carry_summary.py) uses
whole-integer addition, fixed-width reversal, and integer division to
derive interfaces, rather than the author's wrapping routine or digit
carry-loop oracle. It checks complete small words and every exterior
cut, including zero-width words and centers. Additional controls use
long neutral runs and large bases. The all-radius construction above
is checked at many parameter values and at very large t and p, with
the full literal output and both successor-center interfaces compared.

The [report](../results/center_carry_summary_review.json) records the
precise bounded domains, counts, and reviewed source hashes. No
historical producer or inverse-prefix product is replayed. No source
or implementation discrepancy was found.

## 5. Audit of the stationary last-pair iff predicate

The final predicate in
[center-carry-summary.md](center-carry-summary.md) passes independent
proof review. This part uses the carry-strength statements of the frozen
stationary buffer proof, not merely its conclusion that p-1 radial
pairs persist. Specifically, all earlier first-sum digits are fixed;
the second high outgoing carry immediately outside the final supplied
pair is fixed even if that preceding row is neutral, because its
following stationary row forces the carry. At p=1 the separately
proved terminal second carry one supplies the same boundary condition.

Let the stationary state after p pairs be (a,c,d,e,h), and put
E=epsilon_a(C), Delta=E-c. All source root symbols are nonneutral,
so a and the low second carry beta entering the last supplied pair
are fixed before the remaining center is chosen. Only its first-sum
radial total changes, from U* to U=U*+Delta. Therefore

    delta=floor((U+beta)/b), delta*=floor((U*+beta)/b),
    H_in=eta_(a,delta)(C),
    H=floor((U+H_in)/b), H*=floor((U*+e)/b).

The actual second carry entering C is delta at this stage. Replacing
it prematurely by the stationary d would be unjustified; the final
author proof correctly retains eta_(a,delta).

The last low output digit changes by Delta-b(delta-delta*), and its
high partner changes by H-H*, because the farther high carry is fixed.
Thus the last radial difference is exactly

    D=Delta-b(delta-delta*)+(H-H*).

If Delta=1, monotonicity of the floor gives delta-delta* in {0,1}.
Also U+H_in>=U*+e because both H_in and e are bits; hence H-H*
is in {0,1}. If the low carry is unchanged, D is one or two. If it
increases, D is 1-b or 2-b. All are nonzero for b>=3. The case
Delta=-1 gives the negatives of these possibilities and is likewise
nonzero. Positive stationary odd roots have b>=5, so no small-base
exception falls inside the claimed domain.

Consequently D=0 requires epsilon_a(C)=c. Then delta=delta*=d.
If U* is nonneutral, H=H* independently of the selected second-center
carry. If U*=b-1, the two high carries are precisely eta_(a,d)(C)
and e, and D=0 is equivalent to their equality. Together with the
frozen preservation of the first p-1 pairs, this proves the claimed
necessary and sufficient condition for preservation of all p pairs.

The audit also checks the whole-block specialization: the returned
root is (0,0,1,1,1), its final first-sum radial total is nonneutral,
and the predicate reduces to epsilon_0(C)=0, exactly the previously
proved padding domain. The proof uses the selected center responses
only as bits; realizability is needed for their interpretation as an
actual center, not for the sign argument itself.

This addition is a written proof and source audit. The author's broad
stationary-phase checker is not rerun by this review. The earlier
independent spatial controls and arbitrary-radius temporal obstruction
counts remain unchanged; the review report also binds the final author
note containing this predicate.
