# Complete two-critical pulse extinction and all-width stationary growth

**English** · [简体中文](odd-pulse-completion-research-continuation.zh-CN.md) · [Topic index](topics.md)

## Abstract

Every stationary-positive odd base b>=51 whose stationary auxiliary
root has two critical sites and v2(b+5)=2 has complete first-site pulse
extinction by J-1. There is no remaining modulus or reference-order
restriction within this class, and both relative root parities and all
earlier boundary histories are included. The proof combines the previous
analytic theorem for N=2b+7>=2^28 with a complete small-order arithmetic
classification and an independently reproduced finite sufficient-window
cover below that threshold.

The finite cover checks 16775714 moduli and stores a first-hit witness
for every successful modulus. Two implementations produce byte-identical
complete witness sequences. All seventeen failures violate necessary
qualification conditions. A new even-root classification supplies 27
small-order cases, complementing the nine frozen odd-root cases.

The extinction theorem has a stronger consequence than the previously
stated third reset. It removes every twofold predecessor of an interval
word with a first-site pulse. This supplies an all-width theorem: if an
actual retained-width auxiliary trajectory from width n ever has d>=1
outside stationary blocks, then n>=2L+(2L-3)(d-1). First entry, when it
occurs, takes at most three maps, and stationary blocks cannot be lost
and then recovered. Compatible cycles of positive stationary-block growth
returns are therefore impossible in this class.

Combining this result with the single-critical theorem and a direct
zero-critical argument gives the same growth bound for every
stationary-positive odd b>=51 with v2(b+5)=2. In that corollary L
means the stationary word length; it is not assumed to satisfy the
special two-critical modular order formula.

These results concern the specified auxiliary map and stationary structure.
They do not prove termination of arbitrary auxiliary trajectories or
produce a new ordinary Lychrel number. Earlier ordinary constructions
elsewhere in the repository remain valid.

## 1. Definitions and theorem statements

Ordinary reverse-and-add in base b is T_b(n)=n+reverse_b(n), with
canonical digits. A Lychrel seed never reaches a palindrome. Here the
auxiliary system keeps an explicit retained width n, including leading
zeros. If R_n reverses exactly n digits, define

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Each defined Q map increases the retained width by one. Radial symbols
are sums of opposite digits. A stationary root word S is a complete
root-return path whose input and output radial symbols coincide in
each column. Its length L counts radial pairs, not digits or temporal
iterations.

Here stationary-positive means that such a stationary auxiliary root
return exists. In odd bases this is equivalent to 5 not belonging to
{+2^j,-2^j modulo 2b+7: j>=0}, as proved in the
[stationary-ray classification](auxiliary-stationary-rays.md). We take
S to be the primitive ordinary root-return word. The notation v2(a)
denotes the largest integer r with 2^r dividing a. Outside S-depth
is the number of consecutive complete copies of S at the start of
the outside-to-center radial sequence. A critical reference site has
equal first carries and pending digit m: class A has carries 00,
and class D has carries 11.

Except where Section 7 explicitly broadens the hypotheses, qualifying
means stationary-positive, two critical sites,
v2(b+5)=2, and b>=51. Write

    b=2m+1, N=4m+9, g=-2 modulo N,
    L=ord_N(g), P=L/2, J=P-2.

The frozen classification includes digit legality and gives

    N=5 modulo sixteen, gcd(N,30)=1,
    L=4 modulo eight, g^P=-1, L<N/3,
    3/5 in <g>, 5 not in <g>.

All prime divisors of N are at least thirteen and one modulo four.
If $e$ is the logarithm of $3/5$ in $\langle g\rangle$, even $e$ gives odd relative root
parity and odd e gives even relative root parity. The two critical
sites are separated by P columns. Complementing the first site when
necessary puts it in the critical-A orientation at relative phase zero.

The complete phase-two pulse incoming superset has outer rows

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

Every raw carry and pending digit remains subject to its exact legality
conditions. The deleted inner row allows two possible read symbols at
each subsequent phase; this is an exact language reduction from the
superset. Extinction means that no such outer path survives. It is
stronger than controlling only a selected root-reachable trajectory.

**Pulse theorem.** Every qualifying reference has complete first-site
pulse extinction by J-1. Consequently the third inverse row resets
before the second critical site, and every complete four-edge necessary
L-pair chain into S has its penultimate word equal to S.

**Growth theorem.** For every qualifying base, every initial retained
width n, and every defined iterate, outside S-depth d>=1 implies

    n>=2L+(2L-3)(d-1).                                (1)

No width below 2L ever acquires S. At width at least 2L, first S entry,
if it occurs, takes at most three maps. Loss and subsequent recovery
of S is impossible. No compatible cycle of positive S-block growth
returns exists, even when its block counts differ.

## 2. The analytic half of the pulse proof

The preceding [memory continuation](odd-pulse-residual-research-continuation.md)
proves the pulse theorem for N>=2^28. Its main estimate is

    |s_t|<(128/25)sqrt(N)*B(N)*(1+ln(N/12)/2)
                  +7+4W_K+2N/(3(K+1)),
    B(N)=(8/25)ln N+109/300,
    W_K=(14/3)K^2+(58/3)K-48+48/(K+1).

The formal memory uses an exact factorization of imprimitive half-character
sums and vanishing of every even time Fourier frequency. The correction
includes every earlier exceptional carry history. Unit reference coordinates
exclude zero right-hand sides in the short-gap congruence, removing the
gcd loss; the weighted count also charges the length of short gaps.

At K=167, the bound is strictly below (N-105)/36 for every N>=2^28.
The exact positive margin at the cutoff is
506943471155623/820312500, and a monotonicity proof covers all larger
real N. For odd roots this budget makes the balanced orbit encounter
usable before J. For even roots it is below the compulsory centered-root
survival barrier (N-25)/4. The full last-phase audit gives extinction by
J-1 in both cases. The analytic proof and independent reviews remain
frozen; no finite scan is substituted for this unbounded argument.

It remains to treat N<2^28. Split this range by L<=8004 or L>8004.

## 3. Complete small orders for both root parities

Write L=4h, with h odd. For odd relative roots, 3/5=4^j gives

    N divides gcd(4^h+1,3^h-sigma*5^h), sigma in {+1,-1}.

The frozen complete enumeration for every odd h<=2001 gives exactly
nine qualifying moduli. Their full raw extinction frontiers were
independently reconstructed in the preceding checkpoint.

For even relative roots the ratio exponent e is odd. Since g^(2h)=-1,

    (3/5)^(2h)=-1 modulo N,

so a different complete candidate generator is

    N divides gcd(4^h+1,3^(2h)+5^(2h)).                 (2)

Every candidate divisor still needs exact order, actual global ratio
membership, and positivity. Local signs alone do not replace the CRT
phase condition. The new [even-order classification](odd-pulse-finite-arithmetic-even-orders.md)
enumerates complete cyclic groups at bounded order and retains every
candidate disposition.

For odd h<=2001, it computes 1001 gcds, including 626 nontrivial ones,
and 5037 divisor incidences. There are 1052 modulus-congruence candidates,
431 exact-order cases, 83 odd ratio logarithms, and exactly 27 positive
qualifiers. All complete factorizations and 202 distinct factor primes
are checked exactly. This bounds order only; there is no ceiling on N.

Twenty-six cases have direct four-column certificates. The remaining
N=1781 has L=204, m=443, and a compulsory complemented-root visit
at t=90. Its all-history memory is at most F(90)=293, below the
centered survivor requirement m-4=439. It therefore dies by phase 91,
before J-1=99.

The odd and even lists are disjoint and together contain 36 qualifying
moduli with L<=8004. All are extinct. Since L<N/3 and L=4 modulo
eight, every qualifying N<24037 also lies in this order range. Exactly
21 of the 36 moduli lie below 24037. In particular, the smallest
qualifying modulus is 1781, corresponding to base 887.

## 4. The remaining finite cover

Any still untreated reference has N<2^28 and L>8004. Its arithmetic
forces L>=8012, P>=4006, and N>24036. Therefore the complete
necessary modulus superset is

    N=24037,24053,...,268435445,

with exactly 16775714 members. No modulus in this progression is
omitted by a heuristic or a qualification filter.

At every even phase t>=2, the reference and all-history budget are

    w_t=-3*4^((t-2)/2) modulo N,
    |s_t|<=F(t)=2t-3+4 floor((t-2)/3).

The exact lifted memory also retains its required seed congruence.
The local four-column theorem applies to either root parity. With
S=F(t), it suffices that N>=36S+105 and w_t lies in either interval

    [14N+8S+82,23N-4S+1]/128,
    [78N+8S+18,87N-4S-63]/128,

or an antipodal interval. All endpoints are tested as exact integer
inequalities. Any even t<=3998 satisfies t<=P-8, so the four columns
end before J-1. Since F(t) increases, failure of the size premise
permits a safe early stop without losing a later eligible witness.

The [complete cover](odd-pulse-finite-cover-scan.md) finds witnesses for
16775697 moduli and reports seventeen failures. The largest successful
first-hit phase is 120, giving sufficient extinction by 124 in this
residual range. This is a sufficient-window computation; it does not
claim these are the first empty raw phases.

A separately written implementation uses the original radial intervals

    ceil((7m+S-6)/16)<=r<=floor((23m-S-12)/32)

and their coordinate shifts and complements. It independently reconstructs
the entire progression. The two complete two-byte first-hit streams are
byte-identical, not merely equal in aggregate counts. The durable gzip
archive expands to 33551428 bytes and has uncompressed SHA-256
4481c6b5a8f0f72bac2b12b5b6db970aaa61831ed7feb675eb21e1b304a2c3eb.
Integer-width, rounding, early-stop, and terminal-time arguments are
included in the [independent cover review](odd-pulse-finite-cover-review.md).

Every failure is arithmetically inadmissible. Sixteen have gcd(N,30)>1.
The sole coprime value is 617093=43*113*127; modulo 43, -2 has odd
order 7 and cannot generate -1. This contradicts the qualifying antipodal
identity g^P=-1. No failed sufficient test is treated as an actual survivor.

The analytic range, complete small orders, and finite cover with exclusions
are exhaustive. This proves the pulse theorem for the entire qualifying
class, without a residual size or order gap.

## 5. Why extinction gives stronger predecessor emptiness

Let P_(ell1,ell2) be the interval word with lengths ell1 and ell2 at
the first and second critical sites. Both lie in {0,1,2}; P_(0,0)=S.
Write Pre for the complete necessary L-pair inverse-prefix relation.

The [growth deduction](odd-two-critical-growth-completion.md) observes
that every P_(1,ell2) agrees with the first-site length-one word through
the prefix before B=i2-2. Its two inverse rows enter exactly the pulse
superset just proved extinct by B-1. Therefore

    Pre^2(P_(1,ell2))=empty for every ell2.             (3)

The frozen first-site length-two window excludes Pre^2(P_(2,ell2)),
and the two-row reset excludes Pre^2(P_(0,2)). Only P*=P_(0,1)
can have a twofold predecessor among nonstationary interval words.
The third reset and local window give Pre^3(P*)=empty.

These are unrestricted predecessor statements. In particular, every
complete four-edge chain into S forces the penultimate word to be S.
Every actual first entry from width at least 2L therefore takes at most
three maps. Prepending stationary self-edges rules out loss followed
by recovery; this step would not follow from avoiding-language emptiness
alone.

## 6. Closing finite centers and all widths

A source of width 2L-1 has a middle digit z. Its first actual map embeds
in a necessary L-pair edge by replacing that digit with the synthetic
pair sum 2z and reflecting both carry pairs at the center. The reflected
target state is (d,a,f,e,low), where low is the actual central second
digit. This gives a full necessary predecessor of its width-2L image Y.

Conditional entry from Y leaves four possible first-entry horizons from
the short source. The universal short-boundary parity lemma excludes
horizons one and two. The unrestricted four-edge conclusion excludes
horizon four. At horizon three, the penultimate interval word must
be P*, by (3) and the other twofold exclusions. Every complete path
into P* has terminal first-carry parity

    a_L+d_L=m*(0+1)=1 modulo two.

But its actual source Y has exactly 2L digits and no center: the first
addition closes with a_L=d_L, a contradiction. Thus no width 2L-1
source ever acquires S. Smaller widths would have to cross it, so
they cannot acquire S either.

The P_(1,1) possibility is important here. Its total interval length
is even, so terminal parity alone cannot remove it. The stronger
twofold exclusion (3) is what makes the all-width argument close.

Once S first occurs at time j<=3, it persists until any selected later
S occurrence. The exact padding identity lets us strip it and follow
the actual residual center, whose initial width is

    n'=n+j-2L<=n-(2L-3).

Strong induction on n proves (1). Repetition of any compatible positive
S-block return cycle would contradict that fixed-width depth bound.
No assumption about termination of arbitrary residual centers is needed.

## 7. A unified valuation-two growth corollary

In this section only, drop the two-critical qualification: assume b>=51
is odd and stationary-positive, v2(b+5)=2, and let L=len(S) for its
primitive stationary root word. The two-critical order, antipodal, and
coprimality formulas of Section 1 are not hypotheses for the zero-site
or single-site case.

The [stationary classification](odd-stationary-preimages.md) permits
at most two critical sites. The
new two-critical growth theorem and the frozen
[single-critical growth theorem](odd-single-critical-growth.md) cover
the cases of two and one sites. The zero-site case gives an even
stronger coefficient, as follows directly from the same interval and
finite-center premises.

When there are no critical sites, the
[interval classification](odd-interval-pulses.md) has only
the word S. Thus every complete two-edge necessary chain W2->W1->S
has W1=S. Conditional first entry from width at least 2L is at most
one map, and stationary self-edge padding excludes loss and recovery.
A width-(2L-1) source could then first enter only at time one or two;
the [universal short-boundary lemma](odd-interval-centers.md) excludes
both. The [exact padding identity](auxiliary-stationary-rays.md) permits
stripping at entry time j<=1; induction on initial width gives

    n>=2L+(2L-1)(d-1)

for every positive S-depth d. This deduction includes times zero and
one explicitly, rather than applying a previously stated time-t>=2
bound outside its range.

Consequently, for **every stationary-positive odd b>=51 with
v2(b+5)=2**, irrespective of the number of critical sites, the common
bound

    n>=2L+(2L-3)(d-1)

holds for every defined iterate of S-depth d>=1. Conditional first
entry is at most three maps, no width below 2L acquires S, and compatible
positive stationary-block growth cycles are excluded. The zero-site
case retains its stronger coefficient and one-map conditional bound.
This corollary concerns stationary-block growth at valuation two;
it does not extend the pulse construction to other valuations or imply
termination of arbitrary auxiliary trajectories.

## 8. Verification and what remains open

The finite-cover proof is independently reproduced over its full domain.
The small-order arithmetic is independently reconstructed. The new growth
certificate additionally contains complete necessary predecessor languages
and all four actual short-source horizons for bases 887, 3327, and 4191, with
both relative root parities and first-critical orientations represented.
Every alternative center digit and pair sum is retained. Separate raw
column and center equations reconstruct the saved DAGs.

All important derivations, failed shortcuts, and implementation corrections
remain in the topic notes. The [integration audit](odd-pulse-completion-integration-audit.md)
binds the exact evidence and preserves the predecessor checkpoint.
The [separate paper review](odd-pulse-completion-paper-review.md) checks
the complete composition and the zero-critical corollary, including
times zero and one and its broader stationary-word definition of L.
The integration checker is

```sh
python3 -B scripts/check_complete_pulse_checkpoint.py
```

This is a computer-assisted exact theorem with independent mathematical
and implementation reviews, not a proof-assistant formalization. The
two-critical valuation-two class is now closed for the stated pulse
and stationary-growth questions. Other valuations, other reference
structures, nonstationary infinite auxiliary trajectories, and the
connection to new ordinary Lychrel constructions remain research tasks.
