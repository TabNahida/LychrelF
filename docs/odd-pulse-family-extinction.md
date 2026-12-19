# Uniform pulse extinction in an infinite odd base family

## The theorem and its scope

For every integer k>=1 with k=1 modulo four, put

    u=1781^(k-1), N=1781^k, b=(N-7)/2,
    m=(N-9)/4, L=204u, P=L/2=102u.                 (1)

The incoming-superset first-site length-one pulse of the
[one-row reduction](odd-pulse-memory.md) becomes empty strictly before
the relative boundary J=P-2. This is a uniform theorem for all these
infinitely many bases, including all earlier exceptional outer-carry
histories. Here 1781=13*137 is composite.

Consequently the third inverse row has its stationary normalized pending
value at the absolute boundary i2-2. In the complete necessary L-pair
inverse-prefix relation of the [reset theorem](odd-two-critical-reset.md),

    Pre^3(P_(0,1)) is empty.                         (2)

Together with its previous exclusions, this rules out every fourth
avoiding chain in that relation for this family. It does not settle the
same statements for every qualifying odd base. It also does not establish
an unrestricted all-width first-entry bound, arbitrary auxiliary-map
termination, or ordinary reverse-and-add Lychrel existence.

The argument combines two separately proved inequalities: a uniform
upper bound on the memory accumulated from the pulse seed, and a lower
bound required to survive the two columns around an even signed-root
visit. The proof below uses an upper bound on the visit phase; computing
the visit or constructing its enormous root word is unnecessary.

## Coordinates and the imported arithmetic family

For orientation, the retained-width auxiliary map is

    v=c+R_n(c), Q_b(c,n)=(v+R_n(v)+1,n+1), v<b^n,

where R_n reverses exactly n base-b digits. Its stationary carry
coordinate multiplies by g=-2 modulo N=2b+7=4m+9. The root coordinate
is 5/2, and the two critical coordinates are -3/4 and 3/4; fractions
here denote modular division. The [arithmetic family proof](odd-prime-power-families.md)
establishes positivity, exactly two critical sites, and the following
facts for every k>=1:

    ord_N(g)=204*1781^(k-1), g^(L/2)=-1,
    g^e=3/5 for an exponent e=1 modulo four.          (3)

Its proof uses the local orders 12*13^(k-1) and 68*137^(k-1), whose
gcd is four, and compatible logarithms 1 modulo 12 and 13 modulo 68.
The 68th-power obstruction modulo 137 excludes the trap value 5.
These are arithmetic proofs for all exponents, rather than a finite
list of sampled bases. Also 1781=5 modulo 16 has order four there, so
k=1 modulo four gives N=5 modulo 16 and m=3 modulo four. Equivalently,
v2(b+5)=2. All required size conditions hold already at b=887, m=443.

Measured from the original root, the critical A phase is e-1=0 modulo
four; the critical D phase differs from it by P=2 modulo four. Both
are even. Their ordering along the root word may change with k.
Choose the first critical site and complement the entire reference
if it is D, so that relative phase zero is critical A. This operation
preserves phase parity and interchanges the two signed roots. The
signed roots have original phases 0 and P, both even. Their relative
phases from either critical site are therefore even as well.

The [critical-to-root lemma](odd-pulse-critical-root-cocycle.md) proves
that precisely one signed root occurs in the critical half-arc, at
relative phase t satisfying

    7<=t<=P-4<J=P-2.                                (4)

In this family t is even. The preceding column and the root column
are entirely inside the noncritical tail where the inner-row deletion
and pathwise memory theorems apply.

## A bound that includes exceptional histories

At relative phase two the complete pulse seed has four raw outer rows

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

For a raw row (a,d,e,f,p), set rho=p+e-f. The lifted memory theorem
assigns an odd integer h and an integer s to every path from this seed:

    2rho=2r+s+h*m, s_2=1.

If z_j is its second-carry switch in column j and s_t^0 is the formal
memory with all switches set to zero, then

    s_t=s_t^0+4Z_t,
    Z_t=sum_(j=2)^(t-1) (-1)^(t-1-j)*z_j.             (5)

The [cocycle proof](odd-pulse-critical-root-cocycle.md) establishes

    |s_t^0|<=2t-3, |Z_t|<=floor((t-2)/3).             (6)

For clarity about the crucial second bound, allowed inner outputs omit
2m. The raw column law consequently forbids consecutive exceptional
switches. Retaining the low second carry gives an eight-state necessary
automaton, with a potential proving the stronger signed bound in (6).
The first two seed columns have no switch; the proof telescopes along
every later raw history. It does not assume that an earlier boundary
has never occurred, or that scalar existence remains exact there.

Define the increasing integer function

    F(t)=2t-3+4*floor((t-2)/3).

Equations (5)-(6) imply |s_t|<=F(t) on every surviving path. As a useful
general corollary, any qualifying even-root instance satisfying

    F(P-4)<m-6                                      (7)

has its pulse empty by relative boundary P-3. This criterion requires
the parity of the actual signed-root visit as well as the size bound.

## The even-root lower bound and the contradiction

Orient first to the positive root 5/2, whose reference normalized value
is r=1. At an even visit the allowed preceding outputs are {0,m}, and
the allowed root-column outputs are {3m-1,4m-1}. For any legal raw
column, its target normalized value is the endpoint exchange of y-rho:
the values -1 and b exchange, and all other legal values are unchanged.

The [two-column root theorem](odd-pulse-root-window.md) therefore gives
the following necessary root-layer values for a path surviving both
columns, regardless of its earlier history:

    rho in {m-2,m-1,m,m+1,b}.                         (8)

Substitute each value into s=2rho-2-h*m, with h odd. The least possible
absolute values of s are, in the same order,

    m-6, m-4, m-2, m, m.                            (9)

Thus survival requires |s_t|>=m-6. Complementation sends rho to 2m-rho,
r to 2m-r, and (s,h) to (-s,-h), so the identical requirement holds
at the negative signed root. The condition includes the preceding
column, not just a freely restarted frontier at the root itself.

Now use (4) and P=102u. Exact integer division gives

    F(t)<=F(P-4)
         =204u-11+4*floor((102u-6)/3)
         =340u-19.

Its distance below the necessary lower bound is

    (m-6)-F(P-4)
      =(1781u-33)/4-(340u-19)
      =(421u+43)/4 >=116>0.                         (10)

This proves (7) for every u=1781^(k-1)>=1. Equivalently, the looser
comparison |s_t|<(10/3)t<340u<m-6 already suffices, since 421u>33.
The exact margin (10) makes all endpoint inequalities explicit.

If the pulse were nonempty after the root column, any such raw path
would obey both |s_t|<=F(t)<m-6 and (9), a contradiction. It is therefore
empty by boundary t+1<=P-3=J-1. Emptiness persists at all later
boundaries. The theorem does not assert a constant extinction delay:
the bound depends on P, hence on the base.

## From extinction to the third reset and fourth avoiding exclusion

Write B=i2-2 for the absolute boundary, to distinguish it from relative
J=P-2. The [history reduction](odd-pulse-memory.md), Section 2, splits
the word emitted by the innermost row of a depth-three stationary-prefix
inverse into three possibilities: S, the first-site length-one pulse,
and the first-site length-two pulse.

In the S sector, the existing two-row reset applies to the other two
rows. The length-two sector is already empty by i1+5<=B. In the
length-one sector, the complete four-column image is contained in the
certified pulse seed, and deleting the inner row is exact for that seed.
The theorem just proved empties this entire incoming superset before B.
Thus every depth-three stationary-prefix stack surviving to B has

    rho_0(B)=rho_1(B)=rho_2(B)=r_B.                   (11)

This implication needs only containment of the actual incoming states
in the seed superset. Equality with the root-reachable seed is not a
premise, and no new large root-to-seed replay is required.

The word P_(0,1) equals S up to B. After complementing the second site
to critical A, (11) sets each of the three normalized values to
R=(7m+3)/4. The [unbounded local reset calculation](odd-two-critical-reset.md),
Section 4, starts with all 4096 triples having that value and arbitrary
carry bits. All are empty after the seven-column length-one window.
This proves (2), with all terminal carries permitted. The same imported
theorem already excludes every other nonstationary interval selection
from a fourth avoiding chain. Therefore no complete necessary chain

    W4 -> W3 -> W2 -> P -> S, P!=S,

exists in this family's L-pair prefix relation. Statements about actual
finite trajectories still require the spatial room and center conditions
of their own theorems; they are not silently inferred here.

## Why the earlier negative controls are compatible

The cocycle note records a hypothetical base-887 restart at relative
phase 90 with memory -71, which survives to J=100. This restart omits
the preceding phase-89 column. It therefore does not satisfy the full
two-column hypothesis used in (8); indeed |-71|<m-6=437. Numerical
compatibility with a memory bound and congruence is insufficient to
establish reachability through that omitted column.

The odd-root local witnesses in the root-window note also do not
contradict this theorem. Their compulsory signed-root visits are odd,
where the two-column alphabet and obstruction are different. Uniform
extinction over all qualifying odd bases remains an open problem.

## Certificate and review

The companion checks the small modular identities supporting (3), the
valuation and parity data, and the exact affine inequality (10) with
rational coefficients. It also checks the general criterion on the
already archived finite arithmetic controls. Those controls are not
the proof for all k; that proof is (3)-(10) plus the cited unbounded
lemmas. No large reference orbit or new raw tail is enumerated.

    python3 -B scripts/certify_odd_pulse_family_extinction.py

The [independent composition review](odd-pulse-family-extinction-review.md)
checks the reset scope and indices. The [cocycle and recovery review](odd-pulse-cocycle-and-recovery-review.md)
and [root-window review](odd-pulse-root-window-review.md) examine the
two main proof ingredients. The certificate is an arithmetic and source
binding record, not a proof-assistant formalization.
