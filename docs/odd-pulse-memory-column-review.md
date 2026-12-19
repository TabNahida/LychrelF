# Independent column review of the pulse-memory reduction
Date: 2026-10-20
Reviewer task: /root/odd_third_reset/pulse_proof_review
Disposition: ACCEPTED. No mathematical correction required in the reviewed scope.

Scope
-----
I reviewed docs/odd-pulse-memory.md, particularly Sections 3--6, against
the raw inverse-column equations and the imported incoming-reset proof.
I also read the new producer, independent checker, tests, certificate
structure, and current handoff. Sections 2 and 7 have a separate review
by /root/reset_math_support; this review does not substitute for that
review. No repository file was edited and no full regression was rerun.

All seven current package hashes matched /tmp/odd_pulse_memory_handoff.json.
The reviewed documentation hash is
3d0f25dae4b42c0760672de0a9bb828a8198b4f1e7a710c0f151f0935ee934dc.
The reviewed certificate hash is
812b2f22dfa20839de28a1a4a8fc80b2c8c82a71ae8543d6a9bcf78e37f7e617.

1. Incoming superset and complete seed
------------------------------------
The imported single-critical incoming-reset argument is prefix-local:
before the FIRST critical site it has encountered no earlier pulse.
Therefore its use here does not assume the missing reset at the second
critical site. The initial eight states are a superset of reachable
states, and the new document consistently distinguishes containment of
root-reachable states from equality of the four-column image of that
superset. The critical-D complementation transforms p to 2m-p and rho
to 2m-rho, as required.

The four required output symbols are, explicitly,

    (9m+1)/4, (m-1)/2, 0, 2m-1.

These follow directly from the five reference values and pulse heights
in (3). The raw column formula (5) is equivalent to the two original
first-addition digit equations together with output=low+p and the two
second-addition carry equations. Enumerating all four target bits and
checking all five digit bounds is complete; no terminal condition has
been silently imposed.

I inspected the affine interval implementation on both sides. The
producer intersects integer half-lines exactly. The checker separately
uses Fraction arithmetic and ceil/floor. Their divisions guard parameter
parity instead of discarding unresolved classes. The 16 residue classes
m=64t+r, r=3,7,...,63 cover every m=3 mod 4 with m>=25, and their parameter
domains have no upper cutoff. Every saved state in all five layers has
the full initial parameter domain. Converting all 16 cases back to
affine functions of m gives precisely the same layer forms.

For a compact audit of those forms, let H=(m-1)/2 and R=(7m+3)/4. Every
letter denoting a bit below is independent unless repeated in a row.
The layers are:

  0: ((1,1,0,f,R+f), (1,1,e,F,R-e+F));

  1: ((1,0,g,f,H-g+f), (1,g,e,F,H+m*g-e+F));

  2: ((1,0,1,1,0), (1,1,e,F,H+1-e+F));

  3: ((0,1,1,1,0), (1,1,e,F,H-1-e+F)), or
     ((1,0,1,1,0), (1,1,e,F,H+m-e+F));

  4: ((0,0,1,f,2m-2+f), (1,0,e,F,H-e+F)).

Thus the counts are 8,16,4,8,8, and the final eight-state formula is
supported on the complete unbounded domain, not merely sampled values.
The 704 state-domain occurrences are 16*(8+16+4+8+8).

2. Exact deterministic inner-row continuation
---------------------------------------------
At the seed the inner normalized value is r=2m-1. In any following
stationary-output column, the universal normalized identity gives

    rho_next = r_next + (b+1)*(E-f),

provided rho=r at the source. Since r_next is interior, 1<=r_next<=b-2,
and every raw normalized value lies in [-1,b], the only possibility is
E=f and rho_next=r_next. This proves the claimed normalized induction
without assuming either carry alignment or the desired conclusion.

If A differs from the source high first carry d_*, then
u-v=a-D+b*(d_*-A), together with 0<=u,v<=b-1, forces u+v=b-1.
With E=f this would give rho_next=(b-1)*(1-f), an endpoint. Therefore
A=d_*. Parity now forces D=(r_next-a) mod 2. Using the stationary parity
identity r_next=c+D_ref mod 2 gives exactly the alternating single
first-carry discrepancy (9).

The formula for x follows by solving the sum and difference:

    x=(r_next-a-D)/2+b*d_*+m*f.

The two first-addition digits in the document are integral and legal
for either f. At the smallest interior value, the parity relation
prevents a negative half-integer or negative digit; at the largest
interior value it prevents a digit exceeding 2m. Likewise x lies in
[0,4m] for either d_* and f. The second digits are
r_next+e-f and r_next-f+F, while the source pending digit is r-e+f.
All are legal for every bit choice because both r and r_next are
interior. This checks the endpoint-sensitive part of the free-alphabet
claim, not only the scalar recurrence.

The initial seed is a Cartesian product in the relevant inner and outer
free bits. Given any outer path choosing x from {C,C+m}, choose its
required inner source f from that symbol, and set the previous inner F
to this f. The preceding inner E becomes the new e, but the established
bounds are independent of e. At the initial boundary f is already free;
at a final boundary F may be chosen arbitrarily. This constructs a
compatible inner path for every outer path. Thus removal of the inner
row gives equality of tail languages from the superset, rather than
only a necessary condition.

3. Normalized quotient and exceptional columns
----------------------------------------------
Put s=u+v. Then

    y-rho=s+f-b*E,    rho_next=s+E-b*f.

For E=f these expressions agree. Mixed E,f force s=b-1 by the low and
pending digit bounds. If (E,f)=(1,0), the pair is (-1,b); if (E,f)=(0,1),
the pair is (b,-1). These are exactly the endpoint exchange tau_b.
Aligned cases have normalized target in [0,b-1], so there is no extra
aligned realization of either endpoint that the producer has omitted.

The producer reconstructs s=rho_next-E+b*f and solves the correct
first-addition equation 2x=s-a-D+b*(A+d). It tests each legal source f
and the remaining raw digit bounds. The discarded target bit F appears
only in the target pending digit rho_next-E+F. Consequently, for every
fixed projected edge (including its symbol x), every legal target F is
available from the same source choice. Every edge reaches the entire
legal target fiber. At rho_next=-1 or b that fiber is a singleton, so
the exceptional endpoints introduce no hidden correlation.

The initial rows are complete fibers, so induction proves path lifting.
This is the necessary reason the normalized quotient may be iterated;
existence of a projection alone would not have sufficed. The bound
8(b+2) follows from three bits and rho in {-1,0,...,b}. The independent
raw checker, which retains both full rows, supplies a useful finite
control but is not needed to replace the written lifting argument.

4. Two-column discrepancy identity
----------------------------------
Let g_j=x_j-S_j. The raw identity gives

    delta_(j+1)+delta_j=g_j+(b+1)*z_j.

At an even relative phase the altered first carries are (c,1-d), so

    g_j = b*(1-2*d_j)+m*(f_j-(1-d_j))
        = 1-2*d_j modulo m.

At the following odd relative phase the first carries are (1-c,d),
and the low target carry is complemented. Therefore

    g_(j+1) = c_(j+1)+d_(j+2)-1 modulo m
            = d_j+d_(j+2)-1 modulo m.

Subtracting the two delta equations, then subtracting d_(j+2)-d_j,
and using b+1=2m+2 gives exactly (14):

    (delta_(j+2)-d_(j+2))-(delta_j-d_j)
      =4*d_j-2+2*(z_(j+1)-z_j) modulo m.

The text introduces the even phase followed by its odd successor
immediately before this formula, so its phase restriction is clear.
The carry-switch correction has the correct sign and coefficient.
The document correctly treats this congruence as necessary, not as a
sufficient path criterion. The residual integer is not confined to the
earlier three-height alphabet.

5. Scope and final assessment
-----------------------------
The finite controls assert extinction only for the 19 specified bases.
The document explicitly leaves uniform extinction, third normalized
reset, uniform fourth-entry exclusion, all-width two-critical growth,
and new ordinary Lychrel existence open. It also explains that a
survivor of the superset would not itself refute the desired reset.
These limits are consistent with the proved statements and with the
certificate/report Boolean scope flags.

No mathematical gap or mandatory correction was found in Sections
3--6. The package is suitable for integration with its present stated
scope. The separate Section 2 and Section 7 review should remain part
of the integration evidence.
