# Independent review of the pulse cocycle, fiber recovery, and divisor obstruction

## Verdict and scope

The three reviewed packages pass this mathematical audit:

* [Critical-to-root cocycle](odd-pulse-critical-root-cocycle.md): the signed
  switch correction bound is valid on every legal raw tail history, including
  earlier ordinary and exceptional endpoints.
* [Interior fiber recovery](odd-pulse-fiber-recovery.md): two consecutive
  interior targets restore the stated full second-carry fiber; the spacing
  theorem and the one-interior-state counterexample have their claimed scope.
* [Odd-order divisor obstruction](odd-threshold-odd-order-obstruction.md):
  the n=77 exclusion and all 809 displayed exponent classes follow without
  any primality claim about the large historical cofactor.

No error was found affecting the proposed uniform extinction deduction for
N=1781^k, k=1 modulo four. Section 5 verifies that composition and the
subsequent normalized-reset implication. The resulting conclusion remains
within the complete necessary fixed-L inverse-prefix relation. It does not
by itself prove unrestricted all-width auxiliary termination or an ordinary
reverse-and-add Lychrel result.

This review does not modify any reviewed document, script, or result file.
The finite checks below support independently checked algebra; they are not
used to extrapolate an unbounded theorem.

## 1. The eight-state potential covers every raw endpoint history

The omitted output 2m is essential. Interior reference targets give
C in [0,m-1] or [2m+1,3m], so neither C nor C+m equals 2m. Without this
omission an exceptional source can remain exceptional, invalidating the
stated transition graph. The omission holds on the exact pulse-tail interval
through J, irrespective of the outer row's own boundary history.

For a legal source let rho=p+e-f and z=E-f. If z=1, the target is b,
source f=0, and y=rho-1. The lower output digit is then

    low=y-p=(rho-1)-(rho-e)=e-1.

Its nonnegativity forces source e=1. Likewise, if z=-1, the target is -1,
source f=1, and y=rho+b. Hence

    low=y-p=(rho+b)-(rho-e+1)=b+e-1,

whose upper digit bound b-1 forces e=0. These are raw digit arguments,
not assumptions of full fibers at a boundary.

At rho=b, legality forces exactly (e,f,p)=(1,0,2m). At rho=-1 it forces
(e,f,p)=(0,1,0). An immediately following exceptional switch would require
output 2m, -2, or 4m+2, as listed in the reviewed note; all are excluded.
The next switch is therefore zero and the next low second carry E equals
the forced source f. This proves the outgoing P -> N,0 and M -> N,1
transitions. For a normal source, including ordinary values 0 and 2m,
allowing either E on a zero-switch edge is a sound relaxation. Any
additional first-carry or pending-digit restriction only removes edges.

Thus every actual raw path maps into the eight-state graph. No scalar
existence quotient after a boundary is needed. In particular the proof
survives the very endpoint-history issue that invalidated earlier shortcuts.

The correction recurrence is Z_(t+1)=-Z_t+z_t. At phase four the frozen
safe prefix gives Z=0 and a normal state. Setting n=t-4 and
A_n=(-1)^n Z_(n+4) gives the exact increment

    Delta=A_(n+1)-A_n=(-1)^(n+1) z_(n+4).

The potential table has 16 directed edges. Independent substitution verifies
3*Delta-1<=V(target)-V(source) on every edge. The initial potential is
zero or one, while the final potential is at most two, so

    3A_n-n<=2.

The complement graph is identical with every z reversed, and its initial
state is again normal. Applying the same inequality to that graph gives
-3A_n-n<=2. Integer rounding now yields

    |Z_t|<=floor((n+2)/3)=floor((t-2)/3).

The separate phase-two and phase-three cases have zero correction. This
establishes the bound for every t>=2 in the allowed tail interval. The
argument does not assert that every abstract graph path is a raw path.

## 2. Quotient formulas, reflection, and the resulting memory bounds

The signed-root position proof correctly excludes phases 0 through 6 by
nonzero divisibility obstructions of size at most 101, and excludes the
last three phases before the opposite critical site by obstructions of
size at most 83. The hypothesis N>=109 suffices. Exactly one signed root
therefore has 7<=t<=P-4. Both signed roots have the same relative parity,
because P is even.

For the quotient formulas, B_n=floor(3*4^n/N) is the integer formed by the
first n base-four digits of 3/N. The complementary coordinate N-3 reverses
the parity of each such digit, including leading zeros. Its parity sum is
n-2*ell(B_n). This checks the sign in the displayed even-phase memory.
At an even visit, Q is odd and B_n=(Q-1)/2; at an odd visit,
Q=2+epsilon modulo four and B_n=(Q-2-epsilon)/4. The latter remainder is
((2+epsilon)N+5epsilon)/4, strictly between zero and N. Substitution in
the one-column memory update gives the stated +3epsilon term in the odd
formula. The modulo-eight and modulo-four consequences agree.

The antipodal digit parity changes sign after P/2 base-four steps. Thus
the reflected sums are constant on even phases and reverse sign on odd
phases, giving s_t^0+s_(t+P)^0=(-1)^t 4A. This is correctly presented as
a formal reference identity across the full cycle. The actual inner-row
deletion is not extended across critical sites by that identity.

The all-path identity is instead

    s_t=s_t^0+4Z_t,
    |s_t|<=2t-3+4*floor((t-2)/3)<(10/3)t.            (1)

The first term is the switch-free reference value; the second retains the
actual exceptional history. Ordinary contacts do not invalidate either
necessary identity. The stated frontier counts use a union over the
2*floor((t-2)/3)+1 possible integer corrections, at most three rho values
for each odd-height class, and the raw carry choices. They remain upper
bounds when several annotations represent one row.

The centered correction band |s_t-s_t^0|<=4*floor((t-2)/3) carries more
information than the absolute linear bound and the common modulo-four
class. The separate odd-root local witnesses are certified against the
latter conditions only; they have not been shown to lie in that centered
band for their actual critical histories. Their obstruction must therefore
be described as one for local legality plus the absolute bounds and residue
class, not for every memory constraint now proved.

The relaxed base-887 control with substituted memory -71 starts at the
root visit itself. It does not include the preceding column. It therefore
does not contradict the even-root two-column barrier: a legal path through
both columns would require |s|>=m-6=437, while 71 is smaller. Its survival
to J demonstrates a limitation of that particular restart, not a failure
of (1), the root-window theorem, or the new family deduction.

## 3. Interior fiber recovery and its sharp limitation

The recovery proof starts from an arbitrary legal raw source, including a
boundary source with forced second carries. For an interior difference
1<=t<=2m-1, its displayed construction has E=f and p'=t-f+F. The digits
low=t+e-f and p' both lie in [0,2m]. The first-addition halves lie in
[0,m], their m*f shifts remain legal, and x lies in [0,4m]. Thus both
choices of target F are genuinely available.

After the first interior target, the source f of the second column is
free. The second target E=f therefore takes both values, and its F is
again free. First-pair evolution depends only on the incoming first pair
and the specified scalar target, so these four rows have the same first
pair. This proves the claimed full four-row fiber, without needing every
first pair to occur.

The multiple-contact lifting theorem follows by induction. Two interior
states between contacts restore exactly the source freedom needed by the
frozen midpoint boundary construction. A terminal suffix needs no further
recovery. The proof is an existence statement for a specified spaced scalar
path, not an equivalence for an arbitrary merged post-boundary scalar
frontier.

The explicit outputs (b+1,0,b+1) give the formal path
1 -> -1 -> 1 -> -1. After the first exceptional target its high second
carry is one; after the following interior target its low second carry
is therefore one. The last exceptional target would require that low
carry to be zero, which is impossible. The first two columns have legal
lifts. This proves that one interior state cannot replace two in the
general sufficient theorem. It does not claim the output word occurs
on a qualifying reference or that every one-gap path fails.

## 4. Odd-order divisor and threshold arithmetic

The n=77 certificate uses only the integer factor identity and
(-2)^809=1 modulo 1619. If a power of -2 were -1 modulo N, raising the
reduced equality to the odd power 809 would give 1=-1 modulo 1619.
Since 1619>2, this is impossible. Neither primality nor exact order is
needed. The ratio between critical coordinates is used only after the
unit check; the separate gcd invariant correctly handles nonunit cases.

The period M=1619*809 simultaneously preserves 4^n and the linear term
-16n modulo 1619. The CRT construction produces one and only one solution
for each residue modulo 809, because gcd(1619,809)=1. Thus it has exactly
809 distinct classes in the displayed period, with density 1/1619 among
exponent classes. No minimal-period premise is used. The elementary
three- and five-divisibility exclusions give 14 excluded classes modulo
30, as stated.

The archive continues to call its original n=77 producer result unresolved.
The new proof resolves the narrower q2-membership question without revising
that historical primality-certificate attempt. This provenance distinction
is correct. It does not independently upgrade the other archived producer
classifications.

## 5. Audit of the uniform 1781-family composition

Use the frozen family N=1781^k, k=1 modulo four, and write

    u=1781^(k-1), L=204u, P=102u,
    m=(1781u-9)/4.

The frozen local logarithms give e=1 modulo four for g^e=3/5, so the
critical A index e-1 is even. The critical D index differs by even P.
Complementing whichever critical site occurs first consequently preserves
the fact that both signed-root visits have even relative phase. The
mandatory signed visit satisfies t<=P-4.

Assume a raw pulse path survived through its two-column window. The new
root-window theorem would force |s_t|>=m-6. But (1) gives

    |s_t| < (10/3)t < 340u,
    m-6=(1781u-33)/4 > 340u,

because 421u>33 for every u>=1. This is a contradiction. The complete
incoming-superset tail is therefore empty by phase t+1<=P-3=J-1.
The argument permits all earlier exceptional switches and uses no assumed
root-to-seed equality. The first-case k=1 has u=1 and satisfies the same
strict inequality; there is no missing small-base exception.

The frozen pulse-memory reduction, Sections 1-2, states that any failure
of the third normalized reset at absolute J_abs=i2-2 must come from this
isolated first-site length-one sector. Its S sector already resets, and
its first-site length-two sector dies by the frozen local theorem.
Emptying the entire sound incoming superset is therefore sufficient to
prove the third normalized reset at J_abs. No equivalence between pulse
nonemptiness and reset failure is being assumed.

Finally the frozen two-critical-reset theorem, Section 4, has an unbounded
4096-state local exclusion for three rows normalized to the reference at
the second site's length-one window. The newly proved reset supplies that
premise with all carries allowed. Hence Pre^3(P_(0,1)) is empty in the same
complete necessary L-pair inverse-prefix relation. The frozen first-site
and second-site length-two exclusions remove every other selection from
a fourth avoiding chain. This closes that fixed-prefix fourth-avoidance
case for the stated infinite 1781-family.

These implications do not add terminal acceptance assumptions. They also
do not remove the fixed-prefix scope. An unrestricted all-width auxiliary
termination theorem or a statement about ordinary reverse-and-add would
need further arguments and is not a consequence asserted by this review.

## 6. Checks performed and evidence boundary

The reviewer independently reconstructed all 16 potential inequalities
and all necessary raw-state types. Exhaustive legal raw edges in odd
bases 5 through 17, omitting only the forbidden output 2m, produced
27,104 edges; every edge belongs to the necessary graph, including
normal sources at ordinary boundaries.

The fiber validator was called through its read-only check function:
18,048 one-column cases, including 2,560 boundary-source cases;
24,832 two-column cases; and 20 false-continuation controls passed.
The odd-order certificate function independently regenerated its integer
identity, all 809 CRT classes, and the 30-class gcd pattern. No factoring,
large old tail replay, or report rewrite was performed.

All 7, 4, and 5 source bindings in the cocycle, fiber-recovery, and
odd-order reports, respectively, matched their files at review time.
The review used the written all-parameter proofs for its unbounded verdicts;
finite checks only guard the algebra and implementation correspondence.

The reviewed primary artifacts have these SHA-256 bindings:

| File | SHA-256 |
| --- | --- |
| `docs/odd-pulse-critical-root-cocycle.md` | `2706822cce1a59d07c9d948f5694cd476a4f80547d29e29011afbf40dc44df4e` |
| `scripts/validate_odd_pulse_critical_root_cocycle.py` | `d5b97ec4193c5f25ed67e4b1b07975b767490f8dda87cad59cccf58fc21975f8` |
| `results/odd_pulse_critical_root_cocycle.json` | `1dc13cd24766aab3ceed2feeddfcf908b180f3c4fe7566f60b9f6ccfe6e80362` |
| `docs/odd-pulse-fiber-recovery.md` | `c3f2a82400b995dab54df67c05a06d6d3f206c05a50b93d6f04c4faa38f32e1f` |
| `scripts/validate_odd_pulse_fiber_recovery.py` | `d4dfa9652f32d521e1e32fc82cc6099b08641b6b44c02a86c198e1dc201e0206` |
| `results/odd_pulse_fiber_recovery_validation.json` | `6f7fb289fcac82d3392ed348a980899e9f32d4618cc2b064378c7495739e2074` |
| `docs/odd-threshold-odd-order-obstruction.md` | `65c221537b4fba72eac3734567657beab287dc809514215233316e7abe740618` |
| `scripts/certify_odd_threshold_odd_order_obstruction.py` | `d0645eb4f0fe218041c6d74d1a620d6e4933a6a79eb7ea59621f4aa1fb09b821` |
| `results/odd_threshold_odd_order_obstruction.json` | `29bbc91c60f545427f8f617bd31a0a88242124dd538cb3496e4d59ad9ce91d57` |
