# Independent review of the longer fatal language and surviving family

## Verdict and evidence

The [longer fatal-language package](odd-pulse-longer-fatal-language.md)
passes independent mathematical and targeted computational review. No
blocking finding was identified. The all-length recurrence, decay and
dimension bounds, all-history finite-base counting bound, unbounded
fatal hierarchy, and nonqualifying antipodal survivor family have the
stated scopes. The last family is a limiting full-occupancy construction;
it is neither an actual odd-root counterexample nor an integer raw path.

This reviewer did not author the package. The
[independent checker](../scripts/odd-pulse-longer-fatal-language-review.py)
imports neither the authored validator nor a historical graph or raw
frontier runner. Its [report](../results/odd-pulse-longer-fatal-language-review.json)
binds the reviewed package and all eleven source hashes in the author's
report. It independently checks:

* The four-state reduction by two explicit occupancy transitions, the
  characteristic polynomial, and all 13 saved even-depth counts using
  the unreduced 24 states.
* The positive-vector inequality and all three finite-grid counts using
  integer modular coordinates and exact guard inequalities.
* Five fatal-hierarchy examples, six complete inverse affine branches,
  and 2100 full-occupancy columns in three selected surviving cycles.
* All recorded clearance margins in the 32 new raw examples, together
  with the saved first-empty-phase metadata.

The 7680 raw edges are the author's saved result, whose implementation
and source bindings were inspected. They were not independently replayed
by this reviewer. This distinction does not affect the all-length proofs,
which use the reviewed clearance theorem and explicit finite transitions.
No old graph, historical suite, or broad base scan was rerun. Only new
reviewer-owned files were written. The frozen checkpoint SHA-256 remains
`f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e`.

## 1. The recurrence counts reference branches without discarding occupancy

Within cell i, the reference map has slope -2 and maps onto the union
of precisely two open half-cells. Each legal choice halves the length
of a cylinder. Thus a depth-k cylinder has length 1/2^(k+1), including
the initial half-cell factor. The subset update retains both beta
choices before intersecting with the next legal height set.

Complementing a cell replaces i by 3-i and H by -H. At either parity
the new K equals -K-1, and replacing beta by 1-beta shows that the
updated subset is exactly negated. This proves the quotient symmetry
without silently identifying two reference branches. When two choices
have the same quotient type they must still be counted twice.

Composing one even transition with one odd transition gives, in the
six-type order A,B,BF,D,C,CF, the rows

    A:  A+CF
    B:  A+BF+C+CF
    BF: A+BF+C+CF
    D:  B
    C:  BF+D+C
    CF: BF+D+C.

Starting with the all-ones empty-word count, B and BF therefore have
identical continuation counts at every even depth, as do C and CF.
Their exact quotient is the displayed four-state matrix M. This is
an invariant finite-state reduction, so it proves the recurrence for
every q rather than merely fitting the saved prefix.

The four initially full cells give B,C,C,B. Consequently there are
2(B_q+C_q)=2U_q surviving depth-2q cylinders. Multiplying by their
individual length 1/(2*4^q) gives total measure U_q/4^q, in a domain
of length two. No normalization factor is missing.

The characteristic polynomial is z^4-3z^3+z^2-2z+1. The independent
checker verifies the determinant at five distinct integer arguments;
both sides are degree-four polynomials, so these exact equalities
certify the identity. Cayley-Hamilton supplies the asserted scalar
recurrence for U_q. The independent unreduced continuation counts
agree with its saved initial values and all 13 reported even depths.

## 2. The measure and dimension conclusions follow at all lengths

With v=(19,48,17,35), direct multiplication gives
Mv=(54,137,48,100), and 7Mv<=20v componentwise. Because M is
nonnegative and the all-ones vector is at most v/17,

    M^q*1 <= (20/7)^q*v/17.

Taking components B and C yields

    U_q <= (83/17)*(20/7)^q,
    mu_q <= (83/17)*(5/7)^q.

The surviving finite-depth sets are nested; their measures tend to zero.
Their infinite intersection therefore has measure zero. For every
s>log(20/7)/log(4), its cover by 2U_q cylinders has total s-content
at most a constant times `((20/7)/4^s)^q`, which tends to zero.
This proves the stated Hausdorff dimension upper bound, without any
claim of optimality.

The explicit recurrence starts at an even phase. The analogous infinite
survivor set at an odd phase lies in the finite union of one-step affine
preimages of the even-phase set: every surviving occupancy at the next
phase is contained in that cell's full occupancy. These affine inverse
branches preserve a dimension upper bound and carry measure-zero sets
to measure-zero sets. Thus the measure and dimension conclusions also
hold for odd starts; no additional exact counting recurrence is needed.
Adding the countable collection of dyadic endpoint preimages would not
alter either upper bound. The finite-base proof instead explicitly
counts every failed endpoint guard.

## 3. The clearance count includes the exceptional histories

For a usable exact reference window with incoming |s|<=S, the imported
clearance theorem gives the sufficient guard

    dist(T^j(r/m),(1/2)Z) >
      (S+2j+2+4*(2^j-1))/(2m), 0<=j<=k.

No switch-free hypothesis is imposed before the window. If all guards
hold, each actual raw trajectory is contained in the complete limiting
occupancy trajectory. A surviving raw start must therefore lie either
in a surviving limiting cylinder or in at least one failed guard.

The first alternative contributes at most

    2U_(k/2)*(floor(m/2^(k+1))+1)

grid points. For the second, the identity T^j(u)=(-2)^j*u modulo two
pulls the half-grid back to 2^(-j-1)Z. Its relevant centers in [0,2]
number 2^(j+2)+1<=5*2^j. The inverse guard radius is epsilon_j/2^j,
so an interval contains at most 2m*epsilon_j/2^j+1 grid points.
Summing, with harmless overcounting, gives exactly the upper bound

    sum_(j=0)^k [5*(S+2j-2)+25*2^j]
      =5(k+1)(S+k-2)+50*2^k-25.

These are closed neighborhoods, so ordinary boundaries, exceptional
contacts, and every dyadic endpoint are included rather than discarded.
The bound counts each integer reference start once or more; it does
not count or limit the number of possible histories at that start.
The fixed initial low carry c is explicit, and counting both c choices
can at most double the upper bound.

If S=o(m), an even k tending to infinity can satisfy both bounds in
the author's (12). The cylinder main term divided by m tends to zero
by exponential decay. Its rounding contribution is at most a constant
times 2^k/m. Also k*S/m<=sqrt(S/m), while the logarithmic upper bound
on k gives k^2/m->0. These observations verify every term in the
density-zero conclusion, including the case of bounded S.

The independent grid checker uses n_j=(-2)^j*r modulo 2m. The guard
fails exactly when

    min((2n_j mod m),m-(2n_j mod m))
      <= S+2j+2+4*(2^j-1).

It reproduces the saved bad-grid and safe-survivor counts without
floating-point distances or the author's reference-iteration function.

## 4. Longer first-fatal words have the claimed exact timing

For small positive u, the even two-column branch 0 -> 3 -> 0 maps
u to 4u and full occupancy {1,3} back to itself. The value 9/64
then follows cells 0,3,1,1,0 with successive occupancies

    {1,3}, {-1}, {1}, {1}, empty.

Thus u=9/(64*4^a) survives its first a full-return blocks and dies
for the first time four columns later, at phase 2a+4. Scaling the
open cylinder (1/8,5/32) by 4^(-a) gives exactly the depth-(2a+4)
cylinder length 1/2^(2a+5). The proof applies to every a>=0; the
five independently checked examples are controls of that induction.

The saved six- and eight-column raw examples have strictly positive
clearance margins at every phase. Their guards and saved nonempty
proper-prefix frontier counts were rechecked, without representing
those examples as an unbounded raw-survival or seed-reachability claim.

## 5. The full-occupancy antipodal branch exists uniformly

Backward interval propagation independently verifies the complete
inverse image of each terminal half-cell for all six branch cases.
This checks whole open intervals, not only selected rational points.
The three affine maps are

    P(u)=4u-2, R(u)=64u-86, Q(u)=4096u-6366.

The prefix sends full cell-one occupancy to {1}; each internal repeated
block returns full cell-two occupancy, the last block yields {-1} in
cell three, and the suffix yields full cell-two occupancy. Both single
and full incoming cell-two cases were checked. Every branch starts at
an odd phase and has even length, so their concatenation preserves
the required parity convention.

The composite branch sends a subinterval of cell one onto all of cell
two. Its inverse, composed with u -> 2-u, is a contraction from the
closed cell-one interval into its interior: the prefix inverse already
lands within [3/4,7/8]. Hence it has a unique interior fixed point.
This justifies existence and strict cell membership, including the
minor open-interval issue that a bare contraction statement would leave.

Direct affine composition gives

    Q(R^a(P(u)))
      =16384*64^a*u-(868352*64^a+48802)/63.

Solving its antipodal equation gives the author's exact rational point.
The half-length is 14+6a=2H. It is even, so complementation preserves
phase parity and provides the second half with negated height subsets.
The full occupancy returns exactly. At any other phase, beginning with
the full legal G-cell contains this cycle's nonempty occupancy, and
monotonicity of the subset update prevents any finite fatal word there.

## 6. Cancellation, order, and the failed actual root relation

For a=6+50k and k not congruent to 4 modulo five, H=25(1+6k) has
the hypotheses of the frozen reviewed family arithmetic. Put M=4^H+1.
The valuation v5(M)=3 is exact. Since H=1 modulo three, M is
coprime to 63; 17 cannot divide M because H is odd and ord_17(4)=4;
23 cannot divide M because that would make -1 a square modulo 23.

The explicit numerator identity

    4*(217088*64^a+12232)=53M+48875,
    48875=125*17*23

therefore gives gcd((217088*64^a+12232)/63,M)=125 exactly. The
factor 63 divides the numerator because 64^a=1 modulo 63. This
proves that x=u_0/4 has reduced denominator N=M/125, and its unit
numerator n satisfies 252n=53N+391. In particular, the division
by 252 in the family formula is justified, not merely assumed.

The frozen family lemma applies with u=1+6k, which is positive, odd,
and coprime to five. Its order, positivity, and root-ratio conclusions
therefore hold for every new family member. The u-reference map is
multiplication by -2 on u/2 modulo one, whose numerator 2n is a unit
modulo N. Its least period is exactly ord_N(-2)=4H. No selected
period test is substituted for that uniform order proof.

The condition 3/5 not in <4> rules out the actual odd-root relation
for the entire family. Its full limiting occupancy cannot establish
integer raw realizability: the clearance theorem transfers fatality
in the opposite logical direction. The source consistently retains
these limits. Its sparse infinite survivor set and the new balanced
critical-coset encounter theorem can therefore coexist without
contradiction.
