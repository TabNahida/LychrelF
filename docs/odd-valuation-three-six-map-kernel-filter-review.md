# Bounded independent review of the six-map kernel classification

The [six-map theorem](odd-valuation-three-six-map-kernel-filter.md) and
[symbolic producer](../scripts/verify_odd_valuation_three_six_map_kernel_filter.py)
pass this source and mathematical audit. No flaw was found in coverage,
integer normalization, domain simplification, or carry branching. The
independent companion verifies all stored failure-domain reductions and
performs separate literal controls. It does not rerun the full symbolic
product or independently reproduce its 27115 final surviving cells.

## Exactness of the unbounded symbolic construction

The two initial domains are t>=1, 0<=k<=4t-1 and t>=1,
4t<=k<=8t. They are disjoint at integer points and exhaust the required
t>=1, 0<=k<=8t. Direct base-b expansion of 2T(b+1)+1 with
b=16t+3 and T=2k+1 gives exactly the producer's initial digit words.
All those initial digits are legal on their stated integer domains.

For an integer affine row r=a*t+b*k+c and g=gcd(a,b)>0,
the variable part of r is a multiple of g. Therefore r>=0 is exactly
equivalent, on integer t,k, to

    (a/g)*t+(b/g)*k+floor(c/g)>=0.

Python's integer `//` supplies this floor even for negative c; using
truncation towards zero would be incorrect. Constant rows are handled
separately. The normalization can change rational solutions but preserves
every integer solution, which is the required property.

Projection eliminates k by every positive/negative coefficient pair and
retains every k-free inequality. The resulting interval is the exact
rational projection of the normalized inequalities. A rationally empty
domain has no integer point, so rejecting it is safe. A nonempty
rational domain is only retained as a possible integer domain. The
producer never counts its mere nonemptiness as an integer witness.

When removing a row r>=0, the producer tests the other rows together
with -r-1>=0. Since normalized r takes integer values, this is exactly
the condition for an integer violation. Proved emptiness of that
containing rational domain makes the deletion integer-equivalent.
Repeated deletions remain safe because each is proved from the current
remaining rows, not from previously deleted rows.

Given legal digits and an incoming bit, every column total lies between
zero and 2b-1. Its carry is therefore exactly zero or one. The producer
tries both possibilities and enforces both digit bounds. Every integer
source consequently follows its unique actual carry sequence. Refining,
normalizing, testing emptiness, and deleting redundant rows do not remove
that source. Conversely each retained integer point obeys the original
column equations. First addition starts with zero; second addition
starts with one; its final bit is appended even if zero. First-addition
overflow is recorded and never propagated as a defined state. Thus any
recorded overflow is a first failure.

These observations prove the algorithm's all-parameter completeness by
induction on columns and maps. The reported layer counts remain results
of the author's completed execution; this review audits the argument
and source rather than independently repeating that execution.

## Review of every stored failure class

The report's second-map domain is

    -8t+k>=0, -7t+k-1>=0, 8t-k>=0.

The first and last force k=8t; the remaining row then gives t>=1.
This is exactly T=2m-1, with no boundedness assumption on m.

The independent checker treats the 33 stored fifth- and sixth-map
failure domains as rational polygons. It constructs feasible boundary
intersections and nonnegative row combinations that eliminate k.
Attained extrema and these global support inequalities certify their
exact t projections. They agree with every stored endpoint and prove
t<=18 in every such domain. The sole fifth-map polygon is exactly
(t,k)=(3,31/2), so contains no integer point.

Exhausting the forced integer range 1<=t<=18, 0<=k<=8t in every
bounded failure domain gives the stated nineteen sixth-map pairs, with
no duplicates. For each pair, independent digit-column arithmetic
verifies the first failure and exactly reconstructs the stored affine
source and first-sum digits. This checks the finite reduction without
importing the author's domain engine or integer-reversal routine.

## Direct formula for the universally killed endpoint

Here digits are least significant first and b=2m+1>=19. At T=2m-1,

    K3=[b-3,b-3,1],
    K3+R_3(K3)=[b-2,b-6,b-1],
    Q(K3,3)=[b-2,b-11,b-2,1].

The first sum has no overflow. The second addition's outgoing carries
are all one, giving exactly the displayed retained width-four word.
Its next first sum is

    [b-1,b-13,b-12,0,1].

All digits are legal and the final one lies outside the allowed
four-digit first-sum width. This proves first failure at map two.
For an independent polynomial check, the defined first Q value is

    2b^3-b^2-10b-2,

and the next first sum is

    b^4+b^3-11b^2-12b-1.

The displayed digits establish the overflow without an asymptotic
estimate or numerical cutoff.

## Independent controls and scope

The [review checker](../scripts/review_odd_valuation_three_six_map_kernel_filter.py)
exhausts every kernel for m=9,17,...,257, totaling 4256 cases. It also
checks selected boundary and rational-grid labels at m=1753,112345,
8*10^12+1, and 8*10^30+1, including the explicit endpoint formulas.
Its [report](../results/odd_valuation_three_six_map_kernel_filter_review.json)
records exact counts and hashes of the reviewed sources and author
report. The author's script hash must match the saved report before
any checks proceed.

This is an independent source audit, exact reanalysis of the stored
failure domains, and bounded literal verification. It is not a full
second execution of the symbolic survivor product, proof-assistant
formalization, or proof of return-graph acyclicity. The endpoint removes
one complete arithmetic orbit from possible D4 cycles; other orbits
remain obligations. Six-step survival alone says nothing about later
failure, stationary entry, or an ordinary Lychrel construction.
