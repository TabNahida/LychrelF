# Two integer heights for arbitrary fixed inverse depth

## 1. The replacement invariant

Let b=2m+1 be any positive odd base in the frozen stationary-Q
classification, let S be its root-return word of length L, and let
M=b+1. The three-height theorem applies to the second inverse layer,
but its heights do not persist unchanged at greater depth. This note
gives a correct replacement for every finite inverse depth d.

For each layer j>=2 and spatial phase i there are two integer
coordinates H_(j,i), K_(j,i) such that

    2^(j-2)*(rho_(j,i)-r_i)
        = m*H_(j,i)+K_(j,i) mod (2^(j-2)*M).          (1)

The initial second-layer coordinates are H_(2,i)=h_i and K_(2,i)=0,
where h_i is the frozen three-height variable. At every fixed j the
new coordinates have explicit polynomial bounds in i, independent of
the base. A single parity bit from the lower layer's integer quotient
is essential when passing from j-1 to j.

This produces an exact finite NFA for every fixed inverse depth whose
state bound is independent of b. At fixed d its number of states per
spatial phase is O((L+1)^((d-2)(d-1))). In bases b=1 modulo 4 with
b>5, a new first-carry rigidity theorem improves the exponent to
(d-2)^2. Constants may grow with d. This is not a bound on d, a proof
that all avoidance layers eventually vanish, or a new Lychrel number.

The languages remain necessary prefix languages with unrestricted
terminal carries. No compatible finite center is assumed. The NFA
bound is not a bound on the size of its determinization.

## 2. Layers and reference coordinates

Write W_0=S and let W_j be a word that can map to W_(j-1) in the
necessary inverse-Q prefix relation. Layer j carries are those of
the transition W_j -> W_(j-1). Their normalized pending value is

    rho_j=p_j+e_j-f_j.

The stationary reference at phase i has first carries (c,d), next
first carries (d,d'), reference symbol s_i, and normalized value r_i.
It satisfies r_i+r_(i+1)=s_i and r_0=r_L=1. The frozen exact one-step
theorem gives rho_1=r. The frozen three-height theorem gives

    rho_2=r+m*h mod M,       h in {-1,0,1}.           (2)

For b>5 the later exact-lift theorem strengthens (2) to equality and
excludes all second-addition carry switches on a complete second
preimage. Base five retains its genuine possible final switch; the
general construction below includes it.

## 3. Comparing one inverse column with the reference column

For a transition of layer j-1, use source first carries a,d_* and
second high carry f, and target carries A,D,E,F. Its input symbol x
is the output symbol read by layer j. The raw column identity is

    2x=rho_(j-1,next)-a-D+b*(A+d_*+f)-E.

Subtract the same identity for the stationary reference. Define

    X=A+d_*+f-d-1,
    Y=c+d'+1-d-a-D-E.

Then, without any digit-range approximation,

    2(x-s)=rho_(j-1,next)-r_next+b*X+Y.              (3)

All carries are bits, so

    -2<=X<=2,     -3<=Y<=3,     -5<=X+Y<=5.         (4)

For a useful refinement put

    g_i=(a_i-c_i)-(d_*,i-d_i).

Since the next reference first low carry is d_i,

    X+Y=g_next-g_i+f-E.                              (5)

Thus when E=f, |X+Y|<=4. If the first carries also agree with the
reference, g is identically zero and X+Y=0.

## 4. The dyadic quotient parity and exact recurrence

Suppose the lower layer's coordinates are known. At the target phase
define its integer quotient and parity by

    q=(2^(j-3)*(rho_(j-1,next)-r_next)
          -m*H_(j-1,next)-K_(j-1,next))/(2^(j-3)*M),
    u=q mod 2,       u in {0,1}.                     (6)

The quotient is an integer by the induction hypothesis. Set all
H_(j,0)=K_(j,0)=0, and update

    H_(j,next)=H_(j-1,next)+2^(j-2)*(X+u)-H_(j,i),
    K_(j,next)=K_(j-1,next)+2^(j-3)*(X+Y+2u)-K_(j,i).
                                                               (7)

To prove (1), put D_j=2^(j-2)*(rho_j-r). The normalized raw equation
of layer j, with its second-carry difference zeta, and (3) give

    D_(j,next)+D_(j,i)
      =D_(j-1,next)+2^(j-3)*(bX+Y)+2^(j-2)*M*zeta.   (8)

Replace D_(j-1,next) using (6). Since q-u is even, its omitted part
is a multiple of 2^(j-2)*M. Finally bX+Y=m*(2X)+(X+Y), and
2^(j-3)*M*u=m*2^(j-2)*u+2^(j-2)*u. These are exactly the two
updates in (7). Equation (1) follows by spatial induction and then
by inverse-depth induction. Both exterior roots have rho=1, so the
initial zero coordinates are valid.

The parity in (6) cannot be dropped merely because the lower layer
was already known modulo its own modulus. The modulus doubles at the
next depth. In a complete base-five depth-three prefix witness, the
last edge has correct heights (-1,2); omitting u gives (-3,0) and a
nonzero residue error 6 modulo 12. A base-51 depth-five accepted edge
also supplies a counterexample, so this issue is not confined to the
base-five exception. Complete edge data, lower states, quotient
parities, and residue errors are retained in the certificate.

## 5. Explicit bounds at every depth

Let B_j(i),C_j(i) bound |H_(j,i)| and |K_(j,i)|. From (4), (7), and
u in {0,1}, one may take

    B_2(i)=1,     C_2(i)=0,
    B_j(i)=sum_(t=1)^i [B_(j-1)(t)+3*2^(j-2)],
    C_j(i)=sum_(t=1)^i [C_(j-1)(t)+7*2^(j-3)].       (9)

In particular the general third-layer bounds are B_3(i)=C_3(i)=7i.
In b>5, equation (2) is exact, so u=0 at depth three. Equation (5)
then improves these to B_3(i)=5i, C_3(i)=4i.

For j>=3 a closed polynomial form, using the appropriate third-layer
constants beta,gamma, is

    B_j(i)=beta*binom(i+j-3,j-2)
           +sum_(k=4)^j 3*2^(k-2)*binom(i+j-k,j-k+1),
    C_j(i)=gamma*binom(i+j-3,j-2)
           +sum_(k=4)^j 7*2^(k-3)*binom(i+j-k,j-k+1). (10)

Use (beta,gamma)=(7,7) in base five and (5,4) in every other positive
odd base. The binomial summation identity proves (10) directly from
(9); the next section improves the starting constants in one infinite
class. These are proven upper bounds, not estimates from experiments.

## 6. First-carry rigidity in every base equal to one modulo four

Suppose b>5 and m is even. Every complete second-predecessor path has
its first carries equal to the stationary reference at every phase.
The stationary-positive assumption from Section 1 still applies.
This class is infinite: every b=20t+9 with integer t>=0 is positive,
because 2b+7=40t+25 is divisible by five, whereas a signed power of
two cannot equal either 5 or -5 modulo that modulus (reduce modulo
five). Also b=1 modulo four, as required.

The initial first carries agree. Assume agreement before the first
possible switch. At an edge without a first switch, A=d_* equals the
reference d, and E=f by the frozen complete-path theorem. Parity of
the raw input equation gives

    D=(rho_next-a) mod 2=(r_next-c) mod 2=d',

because rho_next=r_next+m*h_next and m is even. Hence both next first
carries agree unless a genuine first switch occurs.

The four-landmark theorem restricts such a switch to a critical
reference target or its immediate successor. A switch A!=d_* requires
unequal source first carries: either (a,d_*)=(1,0) or (0,1). But for
even m, a critical A(k=m) target has reference predecessor A(k=m/2),
whose first carries are (0,0). The alternative predecessor C would
require k=(m+1)/2, not an integer. A critical D(k=m) target similarly
has predecessor D(k=3m/2), whose first carries are (1,1); the alternative
B would require k=(3m-1)/2. Finally the successors A(k=0),D(k=2m)
have critical A,D predecessors with equal first carries. Each candidate
for the first switch is therefore impossible, proving the induction.

This supplies a third-depth simplification rather than reusing the
old three-height set. In (3), X=d+f-1 is in {-1,0,1}; equation (5)
gives X+Y=0. At depth three u=0, so

    K_(3,i)=0,          |H_(3,i)|<=3i,
    rho_(3,i)=r_i+(m/2)*H_(3,i) mod M.               (11)

Thus one enlarged integer height suffices in this entire congruence
class. It need not be one of the old three values. In (10) use
(beta,gamma)=(3,0). For later layers B_j has degree j-2 and C_j has
degree at most j-3. The proof does not assert that third avoidance
languages are empty in all these bases.

### Independent all-parameter check of the rigidity step

The validator also checks the first-divergence claim directly, without
using the landmark argument. Write m=2t with integer t>=2, and let k
be the reference pending digit. For reference first carries (c,d),
its allowed interval is respectively

| (c,d) | Interval for k |
| --- | --- |
| (0,0) | 0<=k<=m |
| (0,1) | m<=k<=2m-2 |
| (1,0) | 2<=k<=m |
| (1,1) | m<=k<=2m |

For every reference next bit d', set

    k'=(1+d)*b-2k-1+c-2d',
    r=k+d-c,              r'=k'+d'-d,

and require k' to lie in the corresponding interval for (d,d').
For every h,h' in {-1,0,1} with h+h' in {d-1,d}, enumerate the
second-carry bits e,f,F and a proposed first-carry target (A,D)
different from (d,d'). The frozen exact lift and E=f force

    p =r +m*h -e+f,
    p'=r'+m*h'-f+F,
    low=r'+m*h'+e-f,
    2x=r'+m*h'-c-D-f+b*(A+d+f),
    u=x+c-b*A,             v=x+D-b*d.

Reject an odd right-hand side for 2x. Otherwise require
0<=x<=2b-2 and require each of p,p',low,u,v to be a digit in
[0,b-1]. There are exactly 320 parity-compatible proposed violation
systems. Every expression is affine in the two unbounded integers
t,k. Exact integer elimination finds every system infeasible.

For clarity, the elimination has no finite parameter ceiling: for
inequalities a*t+b*k+c>=0, let P be the least common multiple of
the nonzero |a|. Split k=P*z+j over the finite residues 0<=j<P.
Each inequality then gives an integer affine lower or upper bound
on t, or a one-variable inequality in z. Compare every lower bound
with every upper bound, and intersect the resulting integer bounds
on z. All residue cases have empty intersections. This independent
check covers arbitrary even m>=4, not just the saved base range.

## 7. Exact NFA size and complexity

For a prescribed residue of rho modulo M, at most sixteen carry
states are possible, including the two legal lifts of residue b.
Given H_j,K_j in (1), their combination must be divisible by 2^(j-2).
After division, (1) determines rho_j modulo M uniquely. Therefore
each height pair contributes at most sixteen carry states.

Start with the frozen exact second-predecessor NFA. Its per-phase
bound is 192 in base five and 160 in b>5. In b=1 modulo 4, first
carry rigidity removes the four independent first-carry choices,
improving the bound from 160 to 40. For every later layer append a
carry state and the two heights, and use (7) on every product edge.
The lower quotient parity is computed from the existing lower-layer
state; it does not need a new independent bit of state.

A per-phase bound at spatial index i is consequently

    N_d(i)<=N_2*product_(j=3)^d
                   [16*(2B_j(i)+1)*(2C_j(i)+1)].     (12)

If each intermediate word must differ from S, each inverse composition
also keeps a changed flag. Multiply N_2 by two and each product factor
by two. As before, this condition excludes intermediate S only; it
does not silently subtract the outer input word.

Summing (12) over i=0,...,L gives the total bound. The general per-phase
degree is sum_(j=3)^d 2(j-2)=(d-2)(d-1). In the even-m class it is
sum_(j=3)^d (2j-5)=(d-2)^2. Each local inverse step has a bounded
number of carry choices, so for fixed d the exact graph can be built
in polynomially many arithmetic operations in L. Integer arithmetic
still depends on log b and on coordinate sizes. Construction of the
stationary reference word itself is not charged as constant time.

Coordinates are updated on existing raw-column transitions, so adding
them does not invent a path. Conversely every raw path uniquely
acquires them from its initial zero values and (7). The annotated graph
therefore recognizes exactly the same fixed-depth necessary language.
This proves exactness separately from the size bounds.

## 8. Controls and rejected smaller invariants

The producer constructs both unrestricted and intermediate-avoiding
third-layer products for all 322 positive stationary-Q bases through
1001, compares their languages with the frozen canonical predecessor
engine, and retains extra depths: base five through four, base 51
through seven, and base 767 through four, with avoidance enabled.
The 650 products contain 834,097 annotated state occurrences and
1,771,516 edge occurrences across their separate graphs. These are
finite controls for the all-parameter argument, not its proof. The
independent validator reconstructs the annotated products from raw
columns, checks every coordinate congruence and bound, and verifies
1,024 full symbolic lift identities (512 bit assignments and both
quotient parities) without a numerical base cutoff. Exact counts and
scopes are recorded in the certificate and report.

Selected controls illustrate why both coordinates are retained:

| Base | Depth | Avoid intermediate S | Maximum abs(H) | Maximum abs(K) | Accepted words |
| --- | --- | --- | --- | --- | --- |
| 5 | 4 | Yes | 16 | 6 | 764 |
| 51 | 5 | Yes | 29 | 401 | 14,190,571,945,984 |
| 51 | 6 | Yes | 125 | 944 | 58,016,418,234,368 |
| 51 | 7 | Yes | 116 | 2,924 | 0 |
| 65 | 3 | No | 3 | 0 | 259,407,338,536,540,569,600 |
| 767 | 4 | Yes | 6 | 35 | 0 |

Coordinate maxima include all reachable prefixes in the constructed
graph; the new outer layer is not trimmed to final acceptance. Thus
an empty accepted language can still have nonzero coordinate maxima.
Word counts count distinct input words, not nondeterministic paths.

In exploratory even-m third products the reachable enlarged heights
were contained in {-3,...,3}. This observation has not been promoted
to a theorem. A weak proposed local invariant admitted, in base 65,
reference phase 3 with H=-3, reference symbol s=83, output x=115,
increment (x-s)/(m/2)=2, and carry state (0,0,0,0,64), a legal
input-25 edge to (0,1,0,0,51) that would give H_next=5.
That abstract state is not reached by the actual product. Keeping only
a height interval and a legal normalized residue is therefore too
weak for a proof of the seven-value conjecture. The certified bound
is the polynomial one above.

The two-height coordinates in odd m can require nonzero and growing
K values; the base-51 controls retain such examples through depth
seven. No constant-size height set is inferred from those samples.

## 9. Reproduction and preservation

```sh
python3 scripts/certify_odd_depth_transfer_invariants.py
python3 scripts/validate_odd_depth_transfer_invariants.py
python3 -m unittest tests.test_odd_depth_transfer_invariants
```

All package files are new. The frozen predecessor is
`results/interface_checkpoint_verification.json`, SHA-256
`1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc`.
All 1,389 non-overview bindings are preserved. No novelty claim is made.
