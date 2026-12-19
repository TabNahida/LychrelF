# A uniform four-row cutoff beyond the early valuation-three pulse

## 1. Result and domain

Let b=2m+1 be stationary-positive, have exactly one critical site, and
have v2(b+5)=3. Write S for its primitive stationary radial word, with
L pairs, and P1 for its length-one critical interval word. If

    m>=786433, equivalently b>=1572867,

then the complete necessary fourth predecessor of P1 is empty. Its
inverse carry product is already empty at relative boundary 19 after
the critical site. Terminal carries are unrestricted, and the computation
starts from the full noncritical reset superset, not selected reachable
states. The bound applies to every m=1 modulo 8 above the threshold.

Combining this with the frozen Pre^2(P2)=empty and Pre^3(P3)=empty
gives an unrestricted five-edge conclusion: every complete five-edge
chain into S has penultimate word S. Consequently, an actual auxiliary
trajectory starting at retained width at least 2L first enters S within
four maps, if it ever enters. Loss followed by recovery is impossible.
This note does not assert a minimum initial width or an all-width growth
bound: the short-source boundary must be treated separately.

The result strengthens the earlier selective-family theorem in one
direction. For N_k=7021*2401^k, every k>=1 exceeds this threshold, so
all those members have the conditional bound four. The previously
selected members retain their stronger bound three and all-width theorem.
These statements concern auxiliary Q. No new ordinary Lychrel
construction follows from this continuation.

## 2. Why the window is available on a complete root

The [frozen local theorem](odd-valuation-three-local-windows.md), Section 2,
places every complete depth-four predecessor in the following reset
superset at relative boundary -3, after orienting the critical site as A:

    (a,d,e,f,p)=(0,0,e,f,(m-9)/8-e+f)

in every row. The first three rows have e=1; the outermost e and all
four f bits are free. Thus the seed contains all 32 raw stacks. The
same argument works at the first critical site when there are further
sites, but the complete-root conclusion here is stated only for one site.

The reference normalized values at phases -3 through 1 are

    (m-9)/8, (7m+5)/4, (m-1)/2, m, 0.

For phases j=2,...,19, put z_j=3*2^(j-2). Before the first wrap,

    r_j=2m+2-z_j if j is even,
    r_j=z_j-2    if j is odd.

The classes are B and C respectively. In the ordinary stationary
class ranges, B requires m+1<=r<=2m-1, while C requires 1<=r<=m-1.
The largest even magnitude is z_18=196608 and the largest odd
magnitude is z_19=393216. All inequalities hold already at
m>=393215, hence throughout the stated domain. Each consecutive
reference state satisfies the stationary recurrence. No B or C state
is the root A(k=1). The critical state A(k=m) and its successor A(k=0)
are not the root either. Therefore all 22 columns from -3 through 18
occur strictly before the first root return. Complementation gives the
same conclusion for critical D.

For P1, its height is -1 only at phase zero. The required output is

    y_j=r_j+r_(j+1)-m*(1_(j=0)+1_(j+1=0)).

This specifies the whole product without enumerating a stationary word.

## 3. Exact elimination on an unbounded parameter domain

Split the admissible integers, without omission, as

    m=256*u+r, r=1,9,...,249, u>=3072.

This union equals m>=786433, m=1 modulo 8. Every pending digit and
input symbol is affine in u. For each raw source row (a,d,e,f,p),
each of the sixteen target-bit choices (A,D,E,F) is tested using

    2x=y-p-a-D-e+b*(A+d+E),
    u_digit=x+a-b*A, v_digit=x+D-b*d,
    low=u_digit+v_digit+e-b*E,
    p_next=u_digit+v_digit+F-b*f.

The input must be an integer in [0,2b-2], and all five digits
p,u_digit,v_digit,low,p_next must belong to [0,b-1]. Each such
constraint is an exact affine inequality on the integer parameter.
Their intersection is stored as a closed interval, possibly unbounded.
An odd slope at division by two causes an assertion failure; it is
never used to discard a residue class. All 32 cases pass that guard.
The input of one row is the output required by the next row.

The [producer](../scripts/certify_odd_valuation_three_four_row_cutoff.py)
retains every target stack and unions only overlapping or adjacent
domains of an identical affine stack. Induction on the 22 columns
therefore proves completeness of each saved layer: a legal specialization
is retained at the next layer if and only if its raw column has a legal
target-bit choice. No numerical cutoff is imposed on u.

Every residue case ends in an empty layer at boundary 19. The entire
preceding affine graph is saved in the
[certificate](../results/odd_valuation_three_four_row_cutoff_certificate.json.gz),
so the finite symbolic elimination is inspectable and independently
reconstructible. Earlier layers are nonempty; this is a local-superset
statement, not proof that those stacks are reachable from exterior roots.

## 4. Temporal consequence and the finite-center limitation

The complete interval theorem restricts a nonstationary penultimate
word of a sufficiently long chain into S to P1, P2, or P3. In a
five-edge chain, that penultimate word has four incoming edges. They
contradict Pre^4(P1)=empty, Pre^2(P2)=empty, or Pre^3(P3)=empty,
respectively. Thus the penultimate word is S. Actual first entry at
time five or later from width at least 2L is impossible. A stationary
self-edge can pad any proposed loss/recovery chain, giving the same
contradiction. This argument does not require finite-center closure.

At width 2L-1, reflection can still supply complete necessary prefix
edges, but it does not identify all actual finite sources. In particular,
a possible fourth entry through P1 is not removed by this proof. Applying
the all-width stripping theorem without resolving that boundary would
be unjustified. The precise boundary consequences are left to a separate
review; this certificate asserts neither an exact minimum width nor an
all-width slope.

## 5. Exploration record and rejected stronger claims

The starting idea was to extend the
[known four-row survivor](odd-valuation-three-terminal-row-obstruction.md)
past boundary 11, perhaps indefinitely along a growing-base family.
Complete normalized tests at m=2^220+r, r=1,9,...,249, instead emptied
at boundary 19. Those tests suggested, but did not prove, a uniform cutoff.

A first symbolic run used u>=2000. Some residues were empty at 19,
but others had isolated finite-domain survivors. For example r=57,129,
and 217 retained u=3071; r=201 also retained u=3066. Thus the tempting
claim that m>=512001 suffices is rejected. The final certificate uses
u>=3072 and retains every boundary history within that domain.

An initial scratch reference used (7m+3)/4 at phase -2, accidentally
copying the valuation-two expression. Comparing the frozen valuation-three
reference corrected it to (7m+5)/4 before any symbolic claim was made.
The incorrect scratch run has no evidentiary role.

This result is compatible with the existing complete triple predecessor
of P1 in base 3507 and the unbounded local survivor through boundary 11.
It removes four coupled rows later and only above a stated threshold.
It does not prove arbitrary auxiliary termination, cover all smaller
valuation-three bases, or supply an ordinary reverse-and-add construction.
