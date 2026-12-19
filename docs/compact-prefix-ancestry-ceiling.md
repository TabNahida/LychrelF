# A sharp ancestry ceiling for compact critical-entry prefixes

The compact unbounded-jump family has an exact limitation in its past.
For each base in [the compact construction](compact-unbounded-critical-jumps.md),
all three earliest-entry intermediate prefixes have a genuine one-map
predecessor, but none can occur as the image of two consecutive defined
Q maps. This excludes every choice of exterior digit splits and finite
center, including alternatives to the original constructor.

This is a statement about three specified prefixes. It neither bounds
ancestry of every other critical-entry intermediate nor excludes other
large jumps. The separate
[constructor obstruction](compact-constructor-ancestry-obstruction.md)
remains a useful short image inequality and necessary three-bit filter;
the longer obstruction here closes the alternative that filter leaves.

## 1. Statement and the width condition

Work with retained words: if X has width n and U=X+R_n(X)<b^n, then

    Q(X)=U+R_n(U)+1

has retained width n+1. Leading zero digits remain part of that width.
A radial prefix of length k consists of k genuine disjoint outer pairs.

First define a numerical prefix without requiring a full stationary root.
Let

    nu=1 modulo 4,  nu>=5,
    m=5*2^(nu-1)-3,  b=2m+1=5*2^nu-5.

Put R_0=1, R_nu=0, and, for 1<=i<nu,

    t_i=5*2^(i-1),
    R_i=m+2-t_i  if i is odd,
    R_i=m-2+t_i  if i is even.

Define P_i=R_i+R_(i+1), 0<=i<nu.

**Raw-prefix theorem.** There is no two-row unrestricted radial carry
path V -> W -> P processing these nu pairs. Both rows start at their
ordinary Q root states, and all terminal states are allowed. In
particular, no actual two-map trajectory whose earliest word supplies
nu genuine pairs can end with prefix P.

For the stationary-positive compact family nu=24r+9, r>=0, let
p=nu+2 and T=S[:p]. Consider the following three prefixes C:

* subtract m from T_0;
* subtract m from T_0 and T_nu;
* subtract m from T_0, T_nu and T_(nu+1).

Their common first nu symbols are P. They are precisely the three
endings of the earliest-entry branch in the
[critical-prefix projection theorem](critical-prefix-two-predecessor-projection.md).
Every retained word with any one of these full length-p prefixes has
**no two consecutive Q predecessors**. Indeed its width is at least
2p. A hypothetical two-map source would have width at least
2p-2=2nu+2, supplying more than the nu pairs required by the theorem.
Thus pair creation at the middle does not evade the obstruction.

The [actual-attainment theorem](critical-prefix-actual-two-step-attainment.md)
constructs X -> Y -> Z with each of these prefixes at Y and T at Z.
Consequently the maximum attainable ancestry depth of each specified
prefix is exactly one. This means that some matching Y has a predecessor
and every matching Y lacks two predecessors; it does not assert that
all words with that prefix have a predecessor. No chain of three maps
can reach T through any of these three penultimate prefixes.

## 2. The exact unrestricted two-row relation

Use a raw cut state q=(a,d,e,f,k), with four carry bits and the pending
high digit k. Its root states are

    (0,0,1,0,0), (0,0,1,1,1).

For required output pair y, choose all four next bits A,D,E,F. The only
possible input pair x and the four digits are

    2x=y-k-a-D-e+b*(A+d+E),
    u=x+a-b*A,       v=x+D-b*d,
    low=u+v+e-b*E,   high=u+v+F-b*f.                 (1)

Accept exactly when x is integral, 0<=x<=2b-2, and each of u,v,low,high
lies in [0,b-1]. The next state is (A,D,E,F,high). These are the full
column equations, with no assumed alignment, height bound, or carry
switch deletion.

In a product state (q,z), q is the row W -> P and z is V -> W. Given
P_i, apply (1) to q to obtain an intermediate pair x and next q. Then
apply (1) to z with output x. Starting from all four pairs of roots
and accepting all terminal states is a necessary relation for every
actual compatible two-map trajectory. Arbitrary terminal tails can
only restrict this relation, so emptiness is sufficient for exclusion.

Write rho(q)=k+e-f. The following state description tracks both rows,
not just their normalized values. At a generic boundary i, let the
second-row normalized value be sigma. Each displayed line denotes all
states

    q=(a,d,e,f,R_i-e+f),
    z=(A,D,E,F,sigma-E+F),                           (2)

where f,E,F are three independent bits. Delta, when present, is another
independent bit. The capitals A,D here describe the current second row;
they are not the trial next bits of (1).

| i modulo 4 | (a,d,e) in q | (A,D) in z | sigma |
|---|---|---|---|
| 0 | (1,0,0) | (1,0) | m+t_i-i-2 |
| 1 | (0,0,1) | (0,0) | (m-2t_i+2i+3)/2 |
| 2 | (0,1,delta) | (0,delta) | t_i-i-2+m*delta |
| 3 | (1,1,0) | (1,1) | (3m-2t_i+2i+5)/2 |

**State invariant.** For every 3<=i<nu, every reachable product state
belongs to the line for i. In fact the unrestricted product attains all
states in that line; only containment is needed for the theorem.

## 3. A finite certificate over unbounded parameter domains

Here are the initial layers, also using (2). Each line has f,E,F free.
They follow directly from the four root pairs by (1).

| Boundary | (a,d,e) | (A,D) | sigma |
|---|---|---|---|
| 1 | (0,0,delta) | (0,delta) | (m-5)/2+m*delta |
| 2 | (0,1,0) | (0,0) | 6 |
| 2 | (0,1,1) | (0,1) | m+6 |
| 2 | (0,1,1) | (1,0) | 6 |
| 3 | (1,1,0) | (1,1) | (3m-29)/2 |

Thus their cardinalities are 16,24,8. The boundary-three line agrees
with the invariant since t_3=20. These three substitutions are certified
on the whole half-line m=77+8U, U>=0.

The four generic substitutions are certified on larger domains that
contain every relevant phase of the numerical family. For a fixed
residue choose i_min from 3,4,5,6, and write

    i=i_min+4J,
    t=4i+8+4V,
    m=4t-3+8U,       J,V,U>=0 integers.              (3)

Insert the source line at i with t_i=t, require the pair
R_i+R_(i+1) with t_(i+1)=2t, and compare with the next line. Complete
substitution of (1) gives:

| Source residue | Source states | Product edges | Target states |
|---|---:|---:|---:|
| 3 | 8 | 16 | 8 |
| 0 | 8 | 16 | 8 |
| 1 | 8 | 32 | 16 |
| 2 | 16 | 16 | 8 |

These are finite algebraic checks over infinite orthants. The
[certificate producer](../scripts/verify_compact_prefix_ancestry_ceiling.py)
uses exact rational affine expressions in (1,J,V,U), enumerates all
16 next-bit choices in each row, and makes each decision as follows:

* A fixed odd numerator rejects the candidate. All variable coefficients
  in that numerator are even, so the parity is uniform.
* Otherwise, a digit or input bound with strictly negative constant and
  nonpositive variable coefficients rejects the candidate everywhere.
* Every remaining candidate has all ten bound expressions with
  nonnegative coefficients. It is uniformly legal, and its next state
  equals a state in the indicated target line coefficient by coefficient.

There are no undecided branches or numerical tolerances. The report
stores the accepted transitions and every distinct sign certificate.
This gives a reproducible finite proof of the table on (3), rather than
an inference from sampled values of nu.

To see that (3) covers the needed phases, for 3<=i<=nu-2 one has

    t_i>=4i+8,   t_i=0 modulo 4,
    m>=4t_i-3,   m=5 modulo 8.

The first inequality holds at i=3 with equality and persists under
doubling. The second lower bound follows from i<=nu-2. Its difference
m-(4t_i-3) is divisible by eight, as is clear from the power formulas.
Thus J,V,U in (3) are nonnegative integers. The initial table and these
four substitutions prove the state invariant by induction, for every
nu in the theorem, including nu=5.

## 4. Terminal contradiction

At i=nu-1, the residue is zero and t_i=(m+3)/2. The invariant forces

    q=(1,0,0,f,R_i+f),   R_i=(3m-1)/2.               (4)

The last required output is R_i because R_nu=0. For any next raw state,
the normalized identity derived from (1) is

    rho'=output-rho+(b+1)*(E-f).

Every raw rho' lies in [-1,b]. At (4), output-rho=0, so E=f and rho'=0.
Therefore u+v=(b-1)f=2mf.

If f=0, both u and v must vanish. But v=x+D since d=0, forcing x=D=0.
Then u=1-b*A cannot vanish. If f=1, the low output digit is
u+v+e-b*E=2m-b=-1, also impossible. There is no first-row edge, regardless
of the second-row state or any finite center. The product is empty
after nu symbols, proving the theorem.

## 5. Controls and limits

Run `python3 -B scripts/verify_compact_prefix_ancestry_ceiling.py`.
It writes only its new [report](../results/compact_prefix_ancestry_ceiling.json).
Besides the unbounded affine certificate, a separate integer raw inverse
checks nu=5,9,13,17,33,57,105,249, with first emptiness at nu and at most
24 product states. It reads the five frozen compact controls to check
that the three claimed variants share the forbidden prefix. It never
enumerates a full stationary root cycle or reruns an orbit census.

The family-specific ancestry ceiling is stronger than failure of the
chosen constructor to have a predecessor. It is still not a universal
barrier to critical-cut crossings: other bases and other intermediate
prefixes require their own ancestry analysis. No infinite-orbit or
ordinary Lychrel conclusion is asserted.
