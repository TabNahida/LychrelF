# Finite base-122 center searches and an actual twisted return edge

## 1. What is proved and what remains open

The broad center map from [the period-four construction](compatible-higher-periods.md) is

    Fhat(c,n)=(113M-1-h-R_n(h),n+1),
    M=122^n, h=c+R_n(c)+1-M, domain 0<=h<M.

All widths are retained widths, including zero. This package establishes
finite, computer-assisted exclusions for the selected growth-return
mechanism, and constructs one actual finite return edge. It finds no
cycle, infinite center seed, or ordinary Lychrel number.

* Every selected mixed growth cycle with center width at most seven is
  excluded, with no restriction on its positive edge lengths or number
  of edges.
* At center widths eight and nine, every such cycle whose total number
  of half blocks is not divisible by ten is excluded.
* A width-twelve center has an actual eight-map twisted return to a
  different center. Its source terminates after 98 successful maps;
  the normalized target terminates after 30.

The first two conclusions use complete terminating censuses and necessary
residue laws, not solver UNSAT responses. Their width bounds concern the
residual center, not the growing full numeral. Width-seven arbitrary
centers outside the necessary residue class are not claimed to terminate.
The modularly exceptional cycles at widths eight and nine remain open.

## 2. Full blocks, half blocks, and the exact cycle scope

Write

    S=(199,109,129,116,43,133,113,126),
    P=(199,109,129,116), J_n(c)=122^n-1-c,
    M(C)=P[J(C)]

in radial exterior notation, with a literal retained center C.
The first four columns of the frozen eight-pair tail certificate give
the conditional identity

    F(M(C))=M(Fhat(C)),

where F is the narrow restriction, and every broad inner domain is
allowed. To check this directly, consume P and emit 242-P. Starting
at (1,1,0,1,10) ends at exactly (0,0,1,f,111+f), f=0,1;
starting at (1,1,0,0,9) has no path. The new validator independently
enumerates all sixteen inward carry choices in each of the four
columns and matches the frozen certificate layers. Therefore
G0(P[J(C)])=(242-P)[G1hat(J(C))]. Applying whole-word complement and
the frozen conjugacy G1hat J=J G0hat gives the displayed identity.
This small proof does not depend on a new exterior-classification
certificate. Also M^2(C)=S[C]. Consequently a positive k-half-block edge is

    radial(Fhat^(8k)(C))=radial(M^k(D)),             (1)

where C and D have the same retained width. For even k this is the
previous full-block relation; for odd k the prefix is S^((k-1)/2) P
and the residual literal center is complemented. A finite cycle of such
edges would imply infinite persistence by repeated conditional padding.
This package only uses that sufficient mechanism. It does not classify
all possible infinite center trajectories.

For clarity, a return edge need not be a self-return. The solver's
`fixed_center` option requires D and C to have the same complete radial
word, including the middle digit. Without it, D is unrestricted. These
are different questions and are recorded separately.

## 3. Necessary residues for mixed half-block cycles

The [full-block residue derivation](base122-center-return-residues.md)
gives

    Fhat(c)-95=-4(c-95) modulo 121.

The pair sum of P is 553=69 modulo 121, and complement sends c to -c
in that modulus. Since 69=2*95 modulo 121,

    M(c)-95=-(c-95) modulo 121.

Combining these statements in (1) yields

    d-95=46^k(c-95) modulo 121,                    (2)

because -4^8=46 modulo 121. The order of 46 modulo 11 is ten, and
46^10=34=1+3*11 modulo 121. It follows that its order modulo 121 is 110.
For a cycle with total half-block count K, therefore,

    (46^K-1)(c-95)=0 modulo 121.

If 10 does not divide K, the coefficient is a unit modulo 121 and every
cycle vertex has c=95 modulo 121. If 10 divides K but 110 does not,
every vertex has c=7 modulo 11. If 110 divides K, this modulus imposes
no restriction. Equation (2) preserves the respective class along all
edges. These calculations also show why testing only one-block
self-returns cannot exclude every mixed cycle.

At odd retained width, any positive even number of Fhat maps has output
112 modulo 123. Prefixing P and complementing act as c -> 101-c modulo
123: the alternating pair sum of P is 103 and J(c)=-2-c. This involution
fixes 112. Full S padding is the identity in this modulus. Thus every
odd-width edge target D in (1), and every odd-width cycle vertex, has

    d=112 modulo 123.                              (3)

The census uses (3) at every odd width. At widths eight and nine it also
uses c=95 modulo 121. The stronger two-modulus condition is 6508 modulo
14883 for odd widths. Conditions for the ten-divisible exceptional
cycles are retained in the derivation but not exhaustively searched here.

## 4. Complete finite enumeration and why digit splits do not matter

A radial center consists of m opposite digit sums s_i in 0,...,242 and,
for odd width, its middle digit u in 0,...,121. One canonical realization
puts min(s_i,121) on the low side and max(s_i-121,0) on the high side.
Every radial center has exactly one such representative.

The integer c+R_n(c) depends only on these sums and the middle digit.
Consequently Fhat's domain and its complete first output are independent
of the source digit splits. All later terms are identical. Termination
of the canonical representative therefore proves termination of every
literal center with that radial data.

The enumerator fixes all but the last pair. At even width it visits
exactly the last sums satisfying

    s_last=95-sum(previous pairs) modulo p,

with p=1 for widths zero through seven and p=121 for widths eight and
nine. Here p=1 means no modulo-121 restriction. At odd width put

    A=sum(previous pairs), B=sum((-1)^i previous_pair_i),
    epsilon=(-1)^(m-1), T=s_last+u, D=s_last-u.

The complete last-pair and middle constraints are

    T=95-A modulo p,       D=epsilon*(112-B) modulo 123,
    0<=T<=363,             -121<=D<=242.

The enumerator takes every T and D in those ranges, keeps the parity
condition T+D even, and checks 0<=s_last<=242 and 0<=u<=121.
The inverse s_last=(T+D)/2, u=(T-D)/2 proves both completeness and
uniqueness. Widths zero and one are handled directly.

A separate Python source counter never enumerates that last-pair
construction. It computes coefficients of

    (1+x+...+x^242)^r

by cumulative sums. At odd width it separates sums of even-indexed and
odd-indexed pairs, then combines their coefficient multiplicities with
the middle digit using the Chinese remainder theorem. Every count below
matches this independently formulated generating-function count.

## 5. Termination results and validation limits

| Width | Necessary class enumerated | Radial sources | Maximum successful maps |
| ---: | --- | ---: | ---: |
| 0 | unrestricted | 1 | 4 |
| 1 | c=112 mod 123 | 1 | 3 |
| 2 | unrestricted | 243 | 130 |
| 3 | c=112 mod 123 | 241 | 129 |
| 4 | unrestricted | 59,049 | 166 |
| 5 | c=112 mod 123 | 58,569 | 165 |
| 6 | unrestricted | 14,348,907 | 262 |
| 7 | c=112 mod 123 | 14,232,249 | 286 |
| 8 | c=95 mod 121 | 28,816,400 | 245 |
| 9 | c=95 mod 121 and c=112 mod 123 | 28,581,652 | 279 |

Every source fails its next actual first-domain test before the declared
cap of 1024; there are no cap survivors. Exact failure histograms, not
only the maxima, are stored in the certificate. The verifier reconstructs
every histogram with a second C++ column schedule. The producer propagates
a carry at each column; the second schedule forms the complete uncarried
column sums and normalizes them in a separate pass. They share the
canonical source enumeration and representation. They are not claimed
to be independent implementations of the enumeration algorithm.

The independent generating-function count and the explicit inverse
parametrization justify coverage. A third arithmetic route replays every
maximal-lifetime witness with Python whole integers and retained reversal,
checking every domain and the final failure. It does not re-enumerate all
sources with big integers. This is a finite computer-assisted result,
not a proof-assistant formalization or an all-width termination theorem.

The width-six extremal radial source is (157,49,97). The width-seven
extremal source has pairs (186,104,186) and middle digit 33. The latter
confirms that the bound 286 is attained in its enumerated class.

## 6. An actual eight-map edge

The bit-vector solver found the following canonical source at width 12:

    C=1551506510382796575820563,
    digits least first=(121,121,6,121,49,121,106,0,57,0,50,17),
    radial(C)=(138,171,6,178,49,227).

Exact integer iteration gives

    Fhat^8(C)=488592929763510928169878008555111588384892

at width 20. Its first four radial pairs are P, and complementing the
remaining width-twelve center yields

    radial(D)=(197,150,144,186,226,188).

Thus Fhat^8(C)=M(D) radially, with all eight domains checked. One canonical
realization of D is 6794178622226264252568191. This is a verified edge
between distinct centers, not a cycle. Further literal replay gives
lifetimes 98 for C and 30 for canonical D. The difference also illustrates
why conditional padding should not be replaced by an unproved converse
statement about finite lifetimes.

The [saved witness](../results/base122_center_search_witness.json) retains
the complete source digits and all eight intermediate integer steps; the
independent validator reconstructs every step and the complete
radial target. No solver arithmetic is trusted for this positive claim.

## 7. Exact finite solver formulation and unsuccessful routes

Each map has n retained source digits x, first-sum digits h, and output
digits y. Boolean carries a and b impose

    x_i+x_(n-1-i)+a_i=h_i+122*a_(i+1),
    a_0=a_n=1,
    h_i+h_(n-1-i)+b_i=(121-y_i)+122*b_(i+1),
    b_0=0, y_n=112-b_n.

The final second carry b_n remains free. Every digit is between zero and
121. All displayed equality sides are between zero and 243, so eight-bit
vectors cannot wrap. Residue sums use wider vectors sized to their exact
maximum sum. An integer linear arithmetic version is also available.
The final padded radial target and optional residual equality are imposed
without discarding middle digits. Canonical initial digit-split symmetry
breaking is complete by Section 4.

Eighteen saved queries cover selected widths, full and half blocks,
fixed and unfixed targets, and both arithmetic encodings. With the system
libz3 4.8.12 and a ten-second query limit:

* Full sixteen-map self-returns at widths 2,3,6,8 returned UNSAT;
  widths 12 and 16 returned unknown. The width-eight integer encoding
  also returned unknown.
* Half eight-map self-returns at widths 6,8,12,16,24 returned UNSAT;
  width 40 returned unknown.
* Unfixed half-block edges at widths 6 and 8 returned UNSAT; width 12
  returned SAT and gave Section 6. Unfixed full-block width 8 returned
  UNSAT; width 16 returned unknown.

The exact SMT text and its SHA-256 are archived for every query. None of
the UNSAT answers has an independent proof certificate and none is used
as a theorem premise. The unknown responses exclude nothing. A separate
newer-libz3 trial on the width-sixteen half-return query also timed out;
solver-version behavior is not mathematical evidence. The useful positive
result is the literal-replayed edge, while the certified negative results
come from the complete finite censuses.

## 8. Reproduction and preservation

```sh
python3 scripts/probe_base122_center_search.py
python3 scripts/certify_base122_center_search.py
python3 scripts/validate_base122_center_search.py
python3 -m unittest tests.test_base122_center_search -v
```

The optional solver probe can return different timing-dependent statuses
or a different SAT witness on another solver build. Regenerating it changes
the artifact bindings and requires recertification; the saved source
itself needs no solver to replay. The complete census producer and verifier
use g++ and temporary executable files. The main certificate binds the
solver artifacts, source, tests, documentation, and frozen predecessor.

The predecessor is `results/boundary_checkpoint_verification.json`, SHA-256
`3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf`.
All 3,122 non-overview bindings are preserved. This package creates only
new files. No prior mathematical certificate, source file, or validation
report is edited.
