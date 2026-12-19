# Exact one-step predecessor languages in every positive odd base

## 1. Result and limits

Let b=2m+1 be an odd base admitting the stationary Q root word S,
where Q(c,n)=(s+R_n(s)+1,n+1), s=c+R_n(c)<b^n. Leading zeros
are retained. The frozen classification says that S exists exactly when
5 is absent from the signed powers of two modulo N=2b+7. Such a base
has m>=2. Write L=len(S), and let q be the number of critical second
sums on its root cycle. Then q is zero, one, or two.

This note proves an exact description of the complete **necessary
one-step prefix predecessor language** Pre(S), at every such odd base,
without a bound on b or L. Encode a predecessor by bits f_0,...,f_(L-1).
At phase i, with reference first high carry d_i, its input symbol is

    x_i = s_i + m*(f_i+d_i-1).                           (1)

All bits are free except for the following disjoint three-bit rules:

* At a critical A state, f_i=1 requires f_(i-1)=f_(i+1)=1.
* At a critical D state, f_i=0 requires f_(i-1)=f_(i+1)=0.

Consequently

    |Pre(S)| = 5^q * 2^(L-3q).                          (2)

Every complete path emitting S ends in exactly the familiar merging
boundary family `(0,0,e,f,1-e+f)`. Thus the two-branch center-transport
identity also holds uniformly in critical bases. A source of retained
width 2L-1 cannot output S in one map, in any positive odd base.

These results explain the first predecessor layer and its critical
carry restrictions. They do **not** bound the iterated avoidance
languages A_j, prove that their eventual empty level exists in every
base, or exclude all critical odd growth cycles. A necessary prefix
path is not asserted to have a compatible finite center. In particular,
the one-step short-source obstruction does not exclude later entry from
that same initial width. Ordinary Lychrel existence remains unproved.

## 2. Reference ranges and the normalized pending digit

Use reference states `(c,d,1-c,1-d,k)` and successor first carries
`(d,d')`. The stationary equations give

    s=b*(1+d)-k-1-d',
    k'=b*(1+d)-2k-1+c-2d',
    r=k+d-c,   r'=k'+d'-d,   s=r+r'.                   (3)

The root cycle avoids the optional-loop coordinates 1 and -1 and,
because it is a cycle of the permutation w -> -2w, also their successors
2 and -2. In the frozen coordinate table these are C(k=0), B(k=2m),
C(k=1), and B(k=2m-1), respectively. The surviving reference ranges are

| Class | c,d | k range |
| --- | --- | --- |
| A | 0,0 | 0 through m |
| B | 0,1 | m through 2m-2 |
| C | 1,0 | 2 through m |
| D | 1,1 | m through 2m |

Thus 0<=r<=2m=b-1. The value zero occurs only at A(k=0), immediately
after critical A(k=m). The value b-1 occurs only at D(k=2m), immediately
after critical D(k=m). All other r values lie in 1 through b-2.
The starting and final reference values are r_0=r_L=1.

For an arbitrary inverse carry path use `(a,d_*,e,f,p)` and normalize
its pending digit by rho=p+e-f. The raw column equations are

    u=x+a-b*A,       v=x+D-b*d_*,
    l=u+v+e-b*E,     P=u+v+F-b*f,
    y=l+p.

They imply

    rho'+rho=y+(b+1)*(E-f),   rho'=P+E-F.               (4)

All carry bits are zero or one and every digit lies in [0,b-1]. Hence
-1<=rho'<=b. At a Q root the first carries equal the reference first
carries and rho=1=r_0.

## 3. Necessity of the bit representation

Suppose the source first carries agree with `(c,d)` and rho=r, and the
edge emits the required s. Equations (3)-(4) give

    rho'=r'+(b+1)*(E-f).

Since 0<=r'<=b-1 and -1<=rho'<=b, either nonzero choice of E-f is
impossible. Therefore E=f and rho'=r'.

The first-addition digits u and v differ by c-D-b*(A-d). If A differs
from d, their digit bounds force x=b-1. There are only two possibilities:

    (c,d,A,D)=(1,0,1,0) or (0,1,0,1).

In either case the column equations force r'=(b-1)*(1-f), so r' is
zero or b-1. For source C, equation (3) then requires either excluded
C(k=0), or k=m,d'=1, which gives illegal k'=-1. For source B it requires
either excluded B(k=2m), or k=m,d'=0, which gives illegal k'=2m+1.
Thus A=d.

After substituting A=d and E=f, the input equation is

    2x=r'-c-D+2b*d+(b-1)*f.                             (5)

Its parity requires D congruent to r'-c modulo two. Equation (3) gives
r'-c congruent to d' modulo two; since both are bits, D=d'. Comparing
(5) with the stationary choice f=1-d now yields (1). This proves by
induction that every path emitting S has reference first carries and
normalized pending value at every phase. In particular, all four
terminal merging boundaries have been established without excluding
critical reference states.

## 4. Sufficiency and the exact three-bit constraints

Let e_i=f_(i-1), with the initial e_0=1. For a proposed bit sequence,
define x_i by (1) and all remaining edge data by

    p_i=r_i-f_(i-1)+f_i,
    l_i=r_(i+1)+f_(i-1)-f_i,
    p_(i+1)=r_(i+1)-f_i+f_(i+1),
    (A,D,E,F)=(d_i,d_(i+1),f_i,f_(i+1)).               (6)

The first two digits are

    u_i=(r_(i+1)+c_i-d_(i+1))/2 + m*f_i,
    v_i=(r_(i+1)-c_i+d_(i+1))/2 + m*f_i.              (7)

Their numerators are even. The reference ranges imply that their
halved terms lie in [0,m], so u_i and v_i are legal. The input symbol
also lies in [0,2b-2]; the only potential values -1 and 2b-1 would
require a reference B target with r'=0 or a reference C target with
r'=b-1, respectively, which the table forbids. Substitution verifies
all column equations exactly.

It remains only to check the three digits in (6). At an interior r
value, adding or subtracting one remains legal. If r_(i+1)=0, the two
adjacent conditions are

    f_(i-1)>=f_i,   f_(i+1)>=f_i.

This is exactly the critical A rule. If r_(i+1)=b-1, the inequalities
reverse, giving the critical D rule. No further restrictions occur.
The initial r_0=1 and final r_L=1 allow both possible exterior root
choices and both final inward high-carry choices. Thus every accepted
bit word really gives a path in the necessary prefix relation, and
all its terminal states have the claimed merging form.

## 5. Disjoint critical neighborhoods and the count

The critical coordinates are `4w_A=-3` and `4w_D=3` modulo N. There
is at most one occurrence of each in a root-return period. Two critical
sites one or two steps apart would imply that N divides one of

    3*((-2)^j-1),  3*((-2)^j+1),   j=1,2.

The nonzero absolute values are 3,9,15, all smaller than N>=17. Such
spacing is therefore impossible. The three-bit neighborhoods are
disjoint. A critical site cannot be the root A(k=1), the final source
C(k=m), or the penultimate site, whose critical successor would have
to be A(k=0) or D(k=2m), not C(k=m). All three-bit neighborhoods are
therefore internal to the L input bits.

At a critical A neighborhood there are four words with middle bit zero
and one word 111. At a critical D neighborhood there are four words
with middle bit one and one word 000. Each has exactly five choices
among the eight unrestricted triples. Multiplying independent choices
proves (2). The final bit is unconstrained, so both values of the final
e carry occur; the final inward high carry is also free. Hence all
four merging boundary states occur, not merely a subset.

Examples of exact predecessor counts are 100 in base five,
26,843,545,600 in base 51, and 46,116,860,184,273,879,040 in base 767.
The first two have q=2, while the last has q=1.

## 6. Exact central consequences

If an actual source of width at least 2L emits S, let c be its remaining
center of width n and M=b^n. The terminal first carries `(0,0)` imply
v=c+R_n(c)<M. The residual output center is exactly

    v+R_n(v)+e+(1-e)*M.

Writing z=Q(c,n), it is z if e=1 and z+(M-1) if e=0. The shifted
branch merges with z after any defined next Q map, by the frozen
center-transport argument. This establishes that calculation uniformly
for critical as well as noncritical positive odd bases.

For a source of width 2L-1, after L-1 pairs its reference state is
C(k=m), so its actual first carries are `(1,0)` and its pending digit
is p=m-1-e+f. With middle input digit a, exact closure requires

    z=2a+1,   l=2z+e-b*f,   l+p=m.

The last equality reduces to

    2z-2m*f=1,

an impossibility by parity. Thus no such short source outputs S in
one step. This is weaker than excluding all later S entry: the frozen
base-five and base-51 trajectories enter after growing beyond width
2L, so they do not contradict the result.

## 7. Verification and unsuccessful extrapolations

The local necessity and sufficiency claims are also checked with exact
unbounded integer arithmetic. Write m=2h+parity. All reference and digit
bounds become integer affine inequalities in h,k. The producer tests
512 inverse-column cases and 128 constructive cases and excludes all
3,200 systems expressing a violation. Its solver splits h into finitely
many residue classes before eliminating k. The independent checker
rebuilds the raw equations and instead splits k and eliminates h. Neither
solver uses a finite box for the base parameter. The critical-coordinate
spacing, bit-language count, and central parity argument are the written
proofs above; this is not a proof-assistant formalization.

The finite controls reconstruct the entire predecessor language in all
58 positive odd bases at most 201 and in base 767. The producer builds
its language directly from the three-bit constraints. The independent
checker enumerates input sums and computes both columns forwards, then
compares exact canonical languages. No word sampling is used. Each
saved language is also checked against the bit constraints and (2).
An exact finite-center preimage check verifies the empty width-(2L-1)
boundary separately in every control base.

The earlier noncritical argument tried to keep only independent symbol
choices T_i. For critical bases this loses precisely the neighbor
conditions in Section 4. The equality Pre(S)=T is false there: in base
five T contains 256 words while Pre(S) contains 100. The old first two
preimage premises nevertheless extend uniformly, as proved here.

The count and local constraints do not explain temporal delays by
themselves. For example, bases five and 51 both have two critical sites,
but their complete avoidance-language ranks are 14 and six. Base 767
has one critical site and rank three, while many other critical bases
have rank two. Consequently neither the critical-site count nor a
universal rank-two assumption is an adequate temporal invariant. The
next unresolved task is to control repeated inverse-language composition,
including correlations across spatial positions and finite centers.

## 8. Reproduction and preservation

```sh
python3 scripts/certify_odd_stationary_preimages.py
python3 scripts/validate_odd_stationary_preimages.py
python3 -m unittest tests.test_odd_stationary_preimages
```

The new files are [the implementation](../lychrelf/odd_stationary_preimages.py),
[producer](../scripts/certify_odd_stationary_preimages.py),
[independent validator](../scripts/validate_odd_stationary_preimages.py),
[tests](../tests/test_odd_stationary_preimages.py),
[certificate](../results/odd_stationary_preimages_certificate.json.gz), and
[validation report](../results/odd_stationary_preimages_validation.json).

The frozen predecessor is `results/closure_checkpoint_verification.json`,
SHA-256 `8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980`.
All 1,277 non-overview bindings are preserved. Every file in this package
is new; no frozen proof or implementation is changed. No novelty claim
is made.
