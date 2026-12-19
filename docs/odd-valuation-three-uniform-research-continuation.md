# Uniform four-row extinction and non-antipodal memory control

## Abstract

We continue the structural analysis of reverse-and-add through a retained-
width auxiliary map in odd bases. For every stationary-positive base
b=2m+1 with one critical site, v2(b+5)=3, and m>=786433, the fourth
complete necessary predecessor of the length-one interval word P1 is
empty. An exact unbounded affine computation reduces every such base
to 32 residue cases and eliminates all four-row stacks at the nineteenth
postcritical boundary. A simple terminal digit gap explains the final
contradiction. Conditional first entry into the stationary word then
takes at most four maps from width at least twice its pair length.

Independently, character completion without antipodal symmetry bounds
formal memory by O(sqrt(N) log^2 N). Together with the previously proved
exceptional-history estimate, this gives a uniform o(N) total-memory
bound on nonrepeating usable interior segments, and the explicit budget
|s_j|<(N-105)/36 for N>=2^36. The prime-support family
N=7021*2401^k also has exactly balanced full formal-memory cycles
despite having no antipodal symmetry.

Both proof routes have separate review. The earlier selected-family
infinitude-to-all-width theorem has also completed its previously missing
end-to-end review. The general finite-center boundary remains unresolved;
no new ordinary Lychrel construction follows from this continuation.

## 1. Setting and what is being proved

For a base b and retained width n, let R_n reverse exactly n digits,
including padding within that retained representation. Define

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

This auxiliary map keeps the carry and width structure available for
proof. Its statements are distinguished from the ordinary reverse-and-add
map c -> c+reverse_b(c), where a Lychrel number never reaches a palindrome.
The repository already contains ordinary constructions in other settings;
none is newly supplied by the present auxiliary continuation.

Let b=2m+1. A stationary-positive base admits the primitive stationary
radial word S described in the
[stationary-ray theory](auxiliary-stationary-rays.md). Let L be its pair
length. A critical site permits a nonstationary interval pulse in a
necessary predecessor word. In the single-critical valuation-three case,
the complete penultimate classification consists of S,P1,P2,P3, where
Pell denotes the pulse of length ell. The valuation assumption is

    v2(b+5)=3, or equivalently m=1 modulo 8,
    N=2b+7=4m+9=13 modulo 32.

Pre^d(P) here means the complete d-row necessary carry relation for
the L-pair word P. It allows all exterior roots and unrestricted terminal
carries. Emptiness therefore excludes every actual finite source,
but nonemptiness alone does not supply a realizable center or orbit.

The existing valuation-three local theorem gives Pre^2(P2)=empty and
Pre^3(P3)=empty. The frozen actual base-3507 fourth-entry example
supplies complete double and triple predecessors of P1. Thus universal
two-row or three-row P1 extinction is false. A four-row argument was
required, rather than a stronger assertion about that disproved target.

## 2. A uniform four-row theorem

**Theorem 1.** Suppose b is stationary-positive, has exactly one critical
site, v2(b+5)=3, and m>=786433. Then Pre^4(P1)=empty. In every
complete five-edge chain into S the penultimate word is S. An actual
trajectory starting at retained width at least 2L enters S within four
maps if it ever enters; loss followed by recovery is impossible.

The [proof package](odd-valuation-three-four-row-cutoff.md) and its
[independent reconstruction](odd-valuation-three-four-row-cutoff-review.md)
contain the complete argument. The key reductions are reproduced here.

Orient the critical site as A. The noncritical prefix forces any
four-row predecessor into a 32-stack superset at relative boundary -3:

    (a,d,e,f,p)=(0,0,e,f,(m-9)/8-e+f),

with e=1 in the first three rows, and all remaining bits free.
There is no assertion that every stack in this superset is reachable;
including all of them strengthens the exclusion.

At phases -3,-2,-1,0,1, the stationary normalized pending values are

    (m-9)/8, (7m+5)/4, (m-1)/2, m, 0.

For 2<=j<=19 they alternate between

    r_j=2m+2-3*2^(j-2)  (even j),
    r_j=3*2^(j-2)-2     (odd j).

The ordinary B/C class bounds hold throughout this segment. None of
its reference states is the root, so the window ends before the first
root return. P1 changes only the height at phase zero, giving

    y_j=r_j+r_(j+1)-m*(1_(j=0)+1_(j+1=0)).

Write m=256u+r, r=1,9,...,249, u>=3072. This is exactly the asserted
parameter domain. Solving the raw column equations for all carry choices
gives affine expressions in u; digit inequalities cut out exact integer
intervals, including infinite intervals. Every possible branch is kept.
An attempted division with an odd parameter coefficient raises an error,
so no congruence class can disappear silently.

For each residue the complete boundary-18 frontier contains 192 raw
stacks. Every one has the same first two normalized rows:

    (0,0,1,2m-196606),
    (0,1,1,(3m-393179)/2).

At the next column the inner row emits only 196607 or m+196607.
The second row has pending digit at least (3m-393181)/2. Hence

    pending_2 - offered_output
      >= (m-786395)/2 >= 19.

A legal output is pending+low with low>=0. Thus every stack fails
at row two and the product is empty at boundary 19. The two outer
rows forced this restricted frontier; deleting them earlier would
invalidate the conclusion about row two.

The independent checker reconstructs 736 complete layers, 238592
affine state/domain records, and 704 reference columns. Seven mutation
controls reject lost states, altered references, finite parameter caps,
and unsupported conclusions. These are finite symbolic proofs over an
unbounded domain, rather than a large-base census.

In a five-edge chain into S, each possible nonstationary penultimate
word has four incoming edges. The new theorem removes P1; the frozen
shallower exclusions remove P2 and P3. The penultimate word must be S.
This gives the temporal bound four, not five. Padding a necessary
relation by stationary self-edges excludes loss and recovery as well.

## 3. The remaining finite-center problem

Theorem 1 does not yet give a minimum initial width or an all-width
growth bound. At width 2L-1, the initial middle digit can be reflected
to obtain a complete necessary prefix edge. The independent review
reduces all possible first-entry times to the following table.

| Horizon from width 2L-1 | Status |
| ---: | --- |
| 1,2 | Excluded by the universal short-boundary lemma. |
| 3 | P2 lacks a double predecessor; the odd P1/P3 carry parity conflicts with the empty center of their width-2L source. |
| 4 | Only P1 remains; its width-(2L+1) source has a middle digit, so the empty-center argument does not apply. |
| 5 or later | Excluded by the unrestricted five-edge theorem and the conditional bound on the first image. |

Let T_(2L+3) be the actual width-(2L+3) language with prefix S.
The entering language at width 2L-1 is exactly its fourth actual
pullback. Determining that language and then its lower-width pullbacks
is the next finite-center task. A complete prefix survivor does not
decide it. The proven base-3507 minimum is specific to that base.

The family N_k=7021*2401^k is single-critical, stationary-positive,
and valuation three. Every k>=1 exceeds the new cutoff. Thus every
such member now has the conditional four-map bound, whether or not
it satisfies the earlier mantissa predicate. The selected members
retain the stronger already proved three-map and all-width conclusions.

## 4. Memory without antipodal symmetry

The arithmetic route concerns the first-site P1 double-product tail,
on a segment starting at relative phase two and remaining in the
interior 1<=r<=2m-1. It need not have only one critical site globally,
but a later critical event cannot be crossed by simply restarting
the deletion argument. Put n=j-2<L=ord_N(-2).

The lifted memory satisfies s_j=s_j^0+4Z_j. Formal memory sets all
exceptional switches to zero; the exact exceptional-history theorem gives

    |Z_j|<=min(floor(n/3),floor(1+W_K+n/(K+1))),
    W_K=(14/3)K^2+(58/3)K-48+48/(K+1).

**Theorem 2.** On this entire usable segment,

    |s_j^0|<=8sqrt(N)(1+ln N)(2+ln N)+3.

Combining the two bounds gives a uniform o(N) total-memory estimate.
In particular N>=2^36 implies |s_j|<(N-105)/36 for every earlier
legal exceptional history.

The [new proof](odd-valuation-three-formal-memory.md) and its
[independent completion review](odd-valuation-three-formal-memory-completion-review.md)
explain why the older two-critical Fourier method extends to this
setting. The essential details are as follows.

Correct the even formal memory by u_j=s_j^0-2d_j. Then u_2=-1 and
u_(j+2)-u_j=4(2d_j-1). Canonical modular coordinates w evolve by
w_(j+2)=4w_j modulo N, and their quarter digit has parity d_j.
Writing f_N(x)=2(x modulo 2)-1 gives

    u_(2q+2)=-1+4*sum_(v=1)^q f_N(-3*4^v modulo N).

Critical root membership forces gcd(N,15)=1, so every prime divisor
is at least seven. Jacobi signs imply ord_N(2)=ord_N(-2)=L is even,
and ord_N(4)=P=L/2. Thus the parity prefix uses fewer than P terms.

For a character of conductor q, let R be the product of primes
missing from q. Inclusion-exclusion and the primitive Gauss bound
give a factor 2^omega(R)*sqrt(q). Since every missing prime exceeds
four, this factor is at most sqrt(N). Parity-weighted sums vanish
for even characters, including the principal character. Odd characters
are bounded by twice a half-interval character sum. Averaging extensions
of a character of <4> over the whole unit group retains the bound
2sqrt(N)(1+ln N), with the essential subgroup-index normalization.

The full time Fourier norm of a prefix is at most 2+ln P. Its
zero coefficient is kept; no antipodality or zero mean is assumed.
Multiplying by the cocycle factor four and adding three proves the
formal bound. Taking K=2000 in the exceptional estimate, exact rational
arithmetic proves the explicit threshold, with positive margin
121361770248241/600300 at N=2^36.

Small memory alone does not prove extinction. At an odd root it can
coexist with admissible odd heights in 2rho=2r+s+hm. A usable fatal
window still needs an encounter argument, or more coupled rows.

## 5. Exact odd-root arithmetic and balanced cycles

If a positive root occurs at odd relative phase 2q+3, then

    Q=(12*4^q-5)/N is an integer congruent to 3 modulo 4,
    s_j^0=-4q+8ell((Q-3)/4)+3,

where ell counts odd base-four digits. This determines the formal
memory from an exact quotient, rather than from a compatible residue
class. Base 3507 has q=6,Q=7 and hence s_j^0=-13, agreeing with
its saved switch-free complete survivor.

For N=7021*7^r, the local orders of 4 give a group of size
348*7^r. Its reduction to the base modulus has the full principal
kernel, so the coset -3<4> consists of every lift of its 348 base
residues. Exactly 174 base residues are odd and 174 even. Each has
7^r lifts spaced by the odd integer 7021; their alternating signs
sum to the base sign. The full parity sum therefore vanishes for
every r. In particular the family r=4k has zero formal-cycle drift.

This is not antipodality: the order of 4 modulo 59 is odd, and an
explicit half-period pair has equal parity. Only the zero time
frequency disappears for this family. Partial-sum control still
requires the Fourier estimate.

## 6. Review closure, failed routes, and reproducibility

The [earlier mantissa composition](odd-valuation-three-mantissa-extinction.md)
now has a [separate end-to-end review](odd-valuation-three-mantissa-composition-review.md).
It checks arithmetic qualification, usable reference range, all-history
window, irrational-rotation infinitude, finite-center parity, and width
induction. No source correction or unresolved proof gap was found.

The cutoff exploration initially sought arbitrarily long four-row local
survivors. The complete products instead produced the new finite
cutoff. A provisional smaller domain u>=2000 had isolated survivors,
so it was rejected before the final u>=3072 theorem. The memory proof
also retains the failed shortcuts: balanced cycles do not imply small
prefixes; removing antipodality requires all time frequencies; and small
odd-root memory does not contradict an existing survivor.

Every inherited non-overview file remains unchanged. New producers,
reconstruction scripts, exact certificates, and review reports are
listed in the [integration audit](odd-valuation-three-uniform-integration-audit.md).
Historical suites and producers were not rerun. The current continuation
is a substantial advance in the odd-base auxiliary proof, while the
general short-source center problem and arbitrary auxiliary termination
remain open within this research program.
