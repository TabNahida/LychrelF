# Independent review of the valuation-three formal-memory bound

## Verdict and scope

The [formal-memory theorem](odd-valuation-three-formal-memory.md) passes
separate mathematical review. The proof controls all formal memory and
all exceptional histories on a nonrepeating usable interior segment.
It establishes the sufficient budget N>=2^36, not inevitable visitation
of a fatal window. Its scope transfer from the older two-critical proof
is valid, including the newly allowed prime seven and lack of antipodality.

This review is by the root researcher, separately from the memory author.
The verifier supplies exact rational and CRT controls; those controls
support the written arguments rather than replace their unbounded claims.
Neither a proof assistant nor a new ordinary Lychrel construction is claimed.

## 1. The corrected reference recurrence

From the even update s'=-s+2-4d and the following odd update,
using c'=d, direct composition gives

    s''-s=6d+2d''-4.

Thus u=s-2d, rather than s itself, has increment 8d-4. The seed
s_2=1,d_2=1 gives u_2=-1. This checks the potentially significant
carry correction explicitly. All four stated coordinate intervals
lie between their respective quarter boundaries of N=4m+9.
Some interval endpoints overapproximate the strict interior, which is
harmless for decoding; the physical segment remains subject to the
stricter interior hypothesis. Since 4w is even and N is odd, the
quotient floor(4w/N) has the same parity as its next canonical residue.
The resulting parity-prefix formula therefore has the stated sign,
initial value, and shift by one base-four step.

Adding 2d to u leaves an even-phase constant -1 or 1. A further
single update changes its absolute constant bound to three. This
justifies the factor four and additive three in the formal-memory bound.

## 2. Period and unit hypotheses

Multiplication by -2 preserves gcd with the odd modulus. A root
coordinate 5/2 and a critical coordinate -3/4 in one orbit therefore
force gcd(N,5)=gcd(N,3)=1. Thus every prime divisor is at least seven.
The frozen Jacobi-symbol argument at N=13 modulo 32 makes the orders
of 2 and -2 both even. Raising either to the other's even order proves
mutual divisibility, so both equal L. Consequently ord_N(4)=L/2=P.

The spatial hypothesis n=j-2<L ensures fewer than P base-four terms,
including when the last spatial phase is odd. There is no unproved
assumption about an arbitrarily long incomplete orbit in the Fourier step.
The inequality L<=phi(N)<N also gives the needed n<N.

## 3. Character completion does not require antipodality

The primitive nonprincipal Gauss argument applies to every odd conductor
q>1. Orthogonality, nonunit vanishing by primitivity, and Parseval give
the unit Gauss magnitude sqrt(q); Fourier inversion gives coefficient
size 1/sqrt(q). A complete period has zero sum, so a character prefix
can be reduced modulo q before geometric-sum bounds are used.

For an induced nonprincipal character, inclusion-exclusion uses only
primes missing from q. If R is their squarefree product, then

    4^omega(R)*q <= R*q <= N,

because all missing primes exceed four. This is the precise place
where the old prime-at-least-thirteen hypothesis can be weakened.
The conductor-one principal character never enters this nonprincipal
estimate. Instead its parity-weighted sum vanishes, as does every
even character, under x -> N-x. Odd characters are nonprincipal and
their parity-weighted sums reduce to twice a half-interval sum.

For K=<4>, each character extends to the whole finite abelian unit
group. The subgroup indicator averages over its d annihilating
characters with coefficient 1/d. Changing variables from h to c*h
adds two unit phase factors and no multiplicative index loss. Hence
the bound 2sqrt(N)(1+ln N) applies even to the trivial time character.
No use of -1 in K occurs in this argument.

The full time Fourier norm of an interval indicator is at most
2+ln P: the zero coefficient costs at most one, conjugate nonzero
frequencies are paired with the sine/harmonic bound, and an even-P
midpoint is retained. This verifies that a nonzero coset mean is not
silently dropped. Multiplying the two bounds and the cocycle factor
four proves B(N)=8sqrt(N)(1+ln N)(2+ln N)+3.

## 4. The explicit total-memory cutoff

The reviewed exceptional estimate applies to every prior legal switch
history, with the same interior and n<L restrictions. Adding its
fourfold correction to B(N) yields, for K=2000,

    |s_j| < alpha*N+7+4W_2000+4N/2001,
    alpha=2227/102400,
    W_2000=37429276000/2001.

The strict inequality follows from ln2<7/10 and n<N. The logarithmic
derivative -1/2+1/(1+ln x)+1/(2+ln x) is negative for x>=2^36,
using ln2>1/2. The rational upper bound at 2^36 therefore applies
to all larger N. Direct subtraction from (N-105)/36 gives a positive
slope 2477719/614707200 and, at 2^36, the positive margin
121361770248241/600300. These are checked without floating point.

The threshold is sufficient, not optimal. In particular the same
coarse linear bound has negative margin at 2^34; the script retains
this negative control so that increasing the domain cannot be justified
merely by reusing the positive-slope argument.

## 5. Odd-root formula and the balanced family

At an odd positive-root phase 2q+3, the congruence gives
Q=(12*4^q-5)/N, an integer congruent to three modulo four. Since N>5,
floor(3*4^q/N)=(Q-3)/4 exactly. Complementing the first q base-four
digits gives u=-1+4q-8ell; the preceding even high carry is zero,
because it is the root's low carry. The final even-to-odd update then
gives s=-4q+8ell+3. At base 3507, q=6 and Q=7 give -13, agreeing
with the frozen switch-free survivor. A small-memory bound cannot
exclude the compatible odd heights one and three at this root.

For N=7021*7^r, the local orders of 4 are 3*7^r,4,29 at
7^(r+1),17,59. The nonzero lifting coefficient nine and binomial
lifting give the first order at every r. CRT gives the product order
348*7^r; reduction onto the base group is surjective with full kernel
size 7^r. Thus the coset is the entire inverse image of its base coset.

The review reconstructs that base coset using a Cartesian product of
the three local groups and CRT, independently of a sequential 348-step
orbit generator. It finds 174 residues of each parity. The lifts
a+7021*l have alternating parity and odd cardinality, leaving the base
sign after summation. This proves balance at every r, not just sampled
moduli. Modulo 59 the order is odd, ruling out -1 in the subgroup.
The cited equal-parity half-period pair also rules out the stronger
negation shortcut. Balance removes only the zero time frequency for
this particular family, not all even frequencies or the need to control
partial sums.

## 6. Verification record

The [review script](../scripts/review_odd_valuation_three_formal_memory_completion.py)
checks the exact cutoff and negative control, the independently built
CRT coset, local orders, the half-period counterexample, the odd-root
arithmetic, all author-report source hashes, and all 2281 inherited
bindings. The [report](../results/odd_valuation_three_formal_memory_completion_review.json)
records these results and the separate review verdict. It does not
rerun historical producers, full root words, or inverse products.
