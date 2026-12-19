# Independent review of the long-orbit extinction route

## Mathematical verdict

The dedicated [long-orbit theorem](odd-pulse-long-orbit-extinction.md)
and Section 7 of the [research continuation](odd-pulse-character-research-continuation.md)
are mathematically valid, using the separately reviewed formal-memory
character estimate and the proved exceptional-gap count. The initial
derivation was also checked before the dedicated source was written.
The theorem proves extinction of
the complete incoming pulse superset by J-1 for every qualifying
N>=2^128 with L>=N/16, irrespective of signed-root parity. The exact
constants below have been independently recomputed with rational
arithmetic. The full dedicated source and corrected standalone paper
have been read and are bound below. The parent integration addendum
records the subsequently finalized companion and report; their independent
implementation review is supplied by the separate second reviewer.

An initial draft required one separate scope correction:
extinction by J-1 does not imply that every earlier local root window
is unreachable from the seed. A path may reach that window and die
later at the interval guaranteed below. The theorem excludes a seed
trajectory surviving through J, including a continuation through such a
window to that endpoint. To assert unreachability of the window itself,
one needs extinction before its left endpoint or another reachability
argument. No ordering of the forced interval hit and the compulsory
root window has been proved here. The archived base-3327 example has
an independently known earlier extinction time and remains valid.

This correction has been verified in the final paper's abstract and
Section 8, and in the integration audit. The dedicated theorem also
states explicitly that it does not locate the fatal interval relative
to a chosen local root window. No reachability overstatement remains
in the reviewed theorem or paper.

## 1. Every actual memory is small

Let N=4m+9, L=ord_N(-2), P=L/2, J=P-2, under the qualifying
stationary-positive two-critical valuation-two assumptions. The earlier
order theorem gives P<N/6. The function

    B(N)=N^(-1/4)(1+ln N)(2+ln N)

decreases above the present cutoff. At N0=2^128,

    16B(N0)<16*129*130/2^32=8385/134217728<1/1024.

The formal-memory theorem therefore gives |s_t^0|<N/1024+3 over
the usable half-arc. Let n=t-2 be the number of columns processed
from the ordinary phase-two seed. The reference coordinates do not
repeat on this arc. With K=64, the exceptional-gap theorem gives

    E<=1+M_64+floor(n/65),
    M_64<=(28*64+21)*2^65=1813*2^65.

The signed correction has |Z_t|<=E. Since n<P<N/6,

    |s_t|<=|s_t^0|+4E
          <N/1024+7+7252*2^65+2N/195.              (1)

The difference between m/16=(N-9)/64 and the right side of (1) is

    (877/199680)*N-[7+9/64+7252*2^65].              (2)

It is positive already at N0 and increases with N. The exact value
at N0 is

    18651727236850600484917178029812546970597/12480.

Thus every actual raw history, with all earlier ordinary and
exceptional boundaries retained, has |s_t|<m/16. The large additive
constant in (1) is finite and explicitly dominated; it is not absorbed
into an unspecified asymptotic constant.

## 2. Density of units in the robust interval

At an even class-A phase, the frozen robust three-column criterion
uses 21m/32<=r<=43m/64 and |s_t|<=m/16. Since class A has
w=r+2m+6, define I as the integer interval with those translated
endpoints. Its real length is m/64, so its number H of integer
residues is at least

    H>=m/64-1=(N-265)/256.

The interval lies wholly in the ordinary class-A coordinate range.
Let U count its residues coprime to N. Inclusion-exclusion over the
squarefree divisors of N gives

    U>=H*phi(N)/N-2^omega(N).

Indeed the count of multiples of each divisor differs from H/d by
less than one. For every odd prime power,

    phi(p^a)/sqrt(p^a)=p^(a/2-1)*(p-1)>=1,

so multiplicativity proves phi(N)>=sqrt(N). Combining this with
2^omega(N)<=2N^(1/4) gives

    U/phi(N)>=1/256-265/(256N)-2N^(-1/4)>1/512     (3)

at N>=N0. All negative terms decrease in magnitude with N; at N0
the comparison is an exact rational inequality. Neither an assumed
prime modulus nor a uniform distribution assertion is used in (3).

## 3. The interval character estimate and its main term

For every nonprincipal character modulo N, the primitive Gauss-sum
argument applies to its inducing primitive nonprincipal character,
whether even or odd. The vanishing of nonunit additive frequencies
uses primitivity, and Parseval gives the Gauss magnitude sqrt(q).
The partial-sum estimate is sqrt(q)*(1+ln q). Inclusion-exclusion
over primes dividing N but not the conductor supplies at most
2^omega(N) such sums. Taking a difference of two partial sums gives
the interval bound

    B_I=2*2^omega(N)*sqrt(N)*(1+ln N).              (4)

Now let K=<4> have order P, and let its index in the unit group be d.
Extend each character of K to the full unit group and average over
the d annihilator characters. For a nontrivial character of K, all
extensions are nonprincipal, so the complete twisted coset sum of
the interval indicator has magnitude at most B_I. For the trivial
character of K, exactly one extension is principal. Its contribution
is U/d=P*U/phi(N); the average of all other extensions has magnitude
at most B_I. This explicitly identifies the main term and prevents
an erroneous factor d in the error.

A normalized time-prefix Fourier expansion has l1 norm at most
2+ln P. The zero frequency contributes the expected n*U/phi(N).
Every remaining term, including the error at zero frequency, is
bounded using (4). Consequently the count of any n consecutive
coordinates in the unit coset -3K lying in I differs from
n*U/phi(N) by at most

    D_N=4N^(3/4)(1+ln N)(2+ln N).                 (5)

This is a prefix count, not merely cancellation over a complete
orbit. The factor four is precisely the factor two in (4) times the
bound 2^omega(N)<=2N^(1/4).

## 4. The forced hit occurs early enough for the terminal conclusion

The usable even phases are 2,4,...,P-6. Their coordinates are
w_(2+2j)=-3*4^j, and their count is

    n=(P-6)/2=L/4-3.

The last possible three-column extinction phase is therefore
P-6+3=P-3=J-1. This verifies the endpoint indices without needing
any information about the signed-root phase.

For L>=N/16, (3)-(5) give a positive lower bound for the visit count:

    count >= n/512-D_N
           > N*(1/32768-4*129*130/2^32)-3/512.

The coefficient is

    63992/2^32=7999/536870912>0.

At N0 the entire lower bound equals

    2595823910713755387538465008589471741/512>0,

and thereafter it increases. At least one usable even reference
column lies in I. Section 1 makes every actual memory there smaller
than m/16, so the raw robust interval theorem kills every history
within three columns. If the seed tail was already empty, the same
conclusion holds trivially. The frozen reset and final local exclusion
then have the same relative endpoint J-1 and absolute reset boundary
i2-2 as the earlier family proof.

The more general sufficient length condition follows directly from
(L/4-3)/512>D_N:

    L>8192N^(3/4)(1+ln N)(2+ln N)+12.

The independent size assumption N>=2^128 is still needed for the
memory and unit-density bounds in this version of the argument.

## 5. Odd-root prime powers

The frozen certificate for N=6661^k gives

    L/N=2220/6661>1/16.

The qualifying valuation-two exponents are k=1 modulo four and
have odd signed-root visits. Since 6661>2^12, every k>=13 satisfies
N>2^156>2^128. Thus all k>=13 with k=1 modulo four satisfy the
long-orbit theorem. This deduction needs no full root word or raw
tail replay at these moduli. It does not certify exponents five or
nine, nor assert a conclusion about nonqualifying exponent classes.

## 6. Standalone-paper clarification review

The paper now defines S, the absolute critical labels i1<i2, and
P_(0,1) before using the reset consequence. A stationary word S is
read and emitted by a root-return path with x=y in each column, and
positivity is identified with the stated modular criterion. P_(0,1)
denotes the classified intermediate word selecting no interval at the
first critical site and a length-one interval at the second. The
paper also spells out a fourth avoiding chain as
W4 -> W3 -> W2 -> P -> S with P!=S, in the defined necessary
inverse-prefix relation. These additions resolve the inherited-notation
issues identified on the earlier draft.

The distinction between the retained-width auxiliary map and ordinary
reverse-and-add is otherwise explicit and sound. The paper correctly
retains arbitrary terminal carries, the possible absence of a finite
center, and the incoming-superset nature of the pulse seed.

## 7. Finalization status

The independently checked constants are recorded above. No source
paper, theorem, validator, report, or historical file was modified by
this review. The paper scope correction is resolved, and the analytic
package has final review metadata. The reviewed text bindings are:

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-long-orbit-extinction.md | 69cd68dfbd8e36532105de333816d2d9e8a8e64607cddcfbd1e9ccc7a23c6e7b |
| docs/odd-pulse-character-research-continuation.md | eb86e7aeda4dcfeb6bac68f39858083421af1b4eef89239fcb3616816cfff3fd |
| docs/odd-pulse-character-bound.md | a616cfca59772f58a2d5581cbceb61db031e3ee0db7f1cee6862e0e260c31f8b |
| scripts/validate_odd_pulse_character_bound.py | 480e9ce8739154b06a33a21b3e4a530b92506ddd182338a458d10e6ec62cfbe3 |
| results/odd_pulse_character_bound.json | 64adee339d051898c42948621794bf35d05be9b5ce70fdad5cac6eee263b1e67 |

## 8. Parent integration addendum

After the mathematical review above was completed, the companion and
report were finalized. The [second independent review](odd-pulse-long-orbit-secondary-review.md)
audits their exact cyclotomic implementation, integer normalization,
reported controls, and final source bindings. The parent integration
checked the following hashes against disk and verified all thirteen
source bindings in the report. This addendum records that completed
provenance; it does not attribute an additional implementation review
to the author of Sections 1-7.

| Source | SHA-256 |
| --- | --- |
| scripts/validate_odd_pulse_long_orbit_extinction.py | b840bac66c7ea6402b9ca64e9129976a91267f76c9e145a83a5466ac00fe58c0 |
| results/odd_pulse_long_orbit_extinction.json | 321681080f716ff90c563011bb05ed057d68a3c9f963fd32f521575a634bd6d0 |
| docs/odd-pulse-long-orbit-secondary-review.md | 6b1f66b88a71d2e0dd3e5e477fdb0c61bfb45fbc514e8ff8f8cb36782c2f0c5f |

All mathematical and implementation review obligations for this package
are complete within the stated evidence boundaries.
