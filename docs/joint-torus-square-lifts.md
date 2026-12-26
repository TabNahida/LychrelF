# Both torus square conditions: an exact prime obstruction of density 213/256

**English** · [简体中文](joint-torus-square-lifts.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

The joint insertion equation `C[n,m]*B+D[n,m]=0` admits a stronger
uniform prime obstruction. Both normalized coordinates `R^n` and
`R^m` must be squares in the norm-one matrix group. Including the
second square condition gives a fixed Galois extension of degree 256
and a rejected prime set of exact natural density

```math
\boxed{\frac{213}{256}=83.203125\%.}\qquad\text{(1)}
```

This improves the explicit filter of
[joint-galois-characters.md](joint-galois-characters.md), whose density
was 25/32=200/256, by a set of density **13/256**. Every rejected good
prime divides no common value C[n,m],D[n,m], at any nonnegative n,m.
At an integer center all powers of such a prime are removable from
every offset divisor bound.

The density is exact for this particular necessary-condition filter,
by Chebotarev. The stronger generator-annihilator test can still
reject additional primes. Neither the density of all forbidden primes
nor a full classification of integer centers is asserted. No new
offset line, integer rectangle, or reverse-and-add trajectory is
searched in this package.

## 2. Inherited two-point reduction and the missing condition

Retain

```math
d=-8151,\quad K=\mathbf Q(\sqrt d),\quad
M=\begin{pmatrix}-7&1\\-16&0\end{pmatrix},\quad R=M/4,
\quad Q(a,b)=16a^2-7ab+b^2.
```

The two possible n coordinates of a common zero are the conjugates of

```math
u={-214643+9169\sqrt d\over864256},\qquad
v={1059627+36167\sqrt d\over864256}.
```

At either branch, the C equation has kernel `t*(c0,-c1)`, where

```math
c_0={-54912-295552\sqrt d\over211},\qquad
c_1={-11860608+1145216\sqrt d\over211}.
```

The previous quantities were

```math
\alpha=2v-7u+2,\qquad
\beta=16c_0^2+7c_0c_1+c_1^2.
```

The n square condition requires alpha to be a square modulo p.
Existence of a norm-one m coordinate requires beta to be a square.
The two possible m coordinates are

```math
Y_\pm=\pm\frac{c_0M-c_1I}{\eta},\qquad\eta^2=\beta.\qquad\text{(2)}
```

The earlier filter imposed only these two conditions on a matching
conjugate branch. The missing condition is that at least one of the
two matrices in (2) must itself be a square in the norm-one group.

Since `S=(M+4I)/2` has determinant one and S^2=R, every actual R^m
is such a square. As before, its trace plus two must therefore be a
square. Define

```math
T=-7c_0-2c_1={24105600-221568\sqrt d\over211}.
```

The two trace-plus-two values in (2) are

```math
\mu_+=2+T/\eta,\qquad \mu_-=2-T/\eta.\qquad\text{(3)}
```

An exact identity controls their interaction:

```math
T^2-4\beta=-15c_0^2,\qquad
\mu_+\mu_-={15c_0^2\over\beta}.\qquad\text{(4)}
```

Thus, after beta is a nonzero square modulo p,

```math
\left(\frac{\mu_+}{p}\right)
 \left(\frac{\mu_-}{p}\right)=\left(\frac{15}{p}\right).\qquad\text{(5)}
```

This gives a useful immediate simplification:

* If (15/p)=-1, exactly one m sign passes; the old filter is unchanged.
* If (15/p)=+1, both signs have the same square character. A branch
  passes exactly when either value in (3) is a square.

The choice of eta in (2) merely exchanges the two tests.

## 3. Good primes and an exact square criterion

The old exceptional set is enlarged only by the explicitly derived
constant prime 8573:

```math
\mathcal E=\{2,3,5,7,11,13,17,19,53,173,211,8573\}.\qquad\text{(6)}
```

Indeed,

```math
N_{K/\mathbf Q}(c_0)
 ={3374411808768\over211}
 ={2^{17}\cdot3\cdot7\cdot11\cdot13\cdot8573\over211}.\qquad\text{(7)}
```

Outside E, c0,alpha,beta and all quantities in (3) are nonzero local
units. The exception is derived from a fixed norm, not from a larger
prime search. Its primality is certified recursively by
`8573-1=4*2143` and `2143-1=2*3^2*7*17`.

For completeness, at these good primes the trace test is also
sufficient for a norm-one matrix Y to have a norm-one square root.
If z^2=trace(Y)+2 is nonzero, Cayley-Hamilton gives

```math
Z=(Y+I)/z,\qquad Z^2=Y,\qquad\det Z=1.\qquad\text{(8)}
```

The matrix Z belongs to the same two-dimensional commutative algebra
as Y. Conversely, if Y=Z^2 with det(Z)=1, then
`trace(Y)+2=trace(Z)^2`. The zero-trace-denominator cases are absent
here by (4),(6),(7).

Consequently the new filter says exactly this: the complete algebraic
common-zero candidate list has at least one pair for which **both
coordinates are squares in the norm-one group**. This is still only
necessary for both coordinates to be powers of the specific generator R.

For a good prime inert in K, reject immediately. For a split prime,
test both conjugate branches. A branch passes precisely when alpha
and beta are squares and at least one value in (3) is a square. If no
branch passes, the prime is uniformly forbidden for every n,m.

## 4. The first five independent square classes

Use primes to mark K-conjugates, and put j=sqrt(15). From the earlier
norm identities, the rational square classes of N(alpha),N(beta)
are

```math
e_1=2110=2\cdot5\cdot211,\qquad
e_2=136306=2\cdot17\cdot19\cdot211.
```

The five classes

```math
\alpha,\alpha',\beta,\beta',15\qquad\text{(9)}
```

are independent in `K^*/K^{*2}`. To prove this, take a putative square
product with exponents a,a',b,b',c in {0,1}. Its rational norm forces
a=a' and b=b', because e1,e2 are independent rational square classes.
The remaining class is `e1^a*e2^b*15^c`. Its seven nontrivial rational
square classes are

```text
2110, 136306, 15, 1615, 1266, 2044590, 969.
```

All are positive nonsquares. None becomes a square in the imaginary
quadratic field K: a positive rational square in K must already be a
rational square, by expanding `(x+y*sqrt(d))^2`. Hence all exponents
vanish. The certificate checks all 31 nonzero exponent vectors,
including the 24 nonsquare-norm cases and seven rational cases.

The standard multiquadratic extension lemma now gives

```math
F_0=K(\sqrt\alpha,\sqrt{\alpha'},\eta,\eta',j),
\qquad [F_0:K]=32.\qquad\text{(10)}
```

We will also use its square-kernel form: in a field obtained by
adjoining square roots of independent classes, a base-field element
becomes a square exactly when its class lies in their span. One
proof is to apply the independent sign changes to its square root.
It is an eigenvector for a sign character, and the monomial basis
has one eigenline for each character. Its square is therefore a base
square times the corresponding product of the adjoined classes.

## 5. Two further independent square roots

Set

```math
\mu=2+T/\eta,\qquad \mu'=2+T'/\eta'.
```

We must prove that mu and mu' remain independent modulo squares in
F0. Numerical samples or separate degree-four computations would not
settle their possible interaction with the earlier alpha extensions.
The following relative norms do settle it.

First work in K(eta). Its nontrivial conjugation sends eta to -eta,
so

```math
N_{K(\eta)/K}(\mu)=15c_0^2/\beta.\qquad\text{(11)}
```

If mu became a square in F0, the square-kernel lemma for F0/K(eta)
would express its class as a product of classes from K, namely
alpha,alpha',beta',15. Their relative norms are squares. But (11)
has K-square class 15*beta, which is nonsquare: its rational norm has
square class e2. This is a contradiction. The conjugate argument
proves that mu' is also nonsquare in F0.

For their product, work in `F=K(eta,eta')`. The extension F0/F is
generated by square roots of alpha,alpha',15, all in K. If mu*mu'
were a square in F0, its class in F would equal a class from K.
Take the norm F/K(eta), conjugating eta' alone. Modulo squares it is

```math
N_{F/K(\eta)}(\mu\mu')
 =\mu^2\frac{15(c_0')^2}{\beta'}
 \quad\sim\quad15\beta'.\qquad\text{(12)}
```

This is not a square in K(eta). The quadratic square-kernel lemma
reduces that assertion to two tests in K:

* 15*beta' is nonsquare because its rational norm has square class e2.
* 15*beta'*beta is nonsquare because its class is the positive rational
  nonsquare 15*e2=2044590.

This contradiction proves product independence. Hence

```math
L=F_0(\sqrt\mu,\sqrt{\mu'}),\qquad
[L:F_0]=4,\quad[L:K]=128,\quad[L:\mathbf Q]=256.\qquad\text{(13)}
```

This is the essential new independence argument. It explicitly
includes all earlier alpha and beta square roots in the base field.

## 6. The two coupled dihedral actions

Write q=sqrt(mu), q'=sqrt(mu'), and define

```math
\widetilde q={c_0j\over\eta q},\qquad
\widetilde q'={c_0'j\over\eta' q'}.
```

By (4), their squares are `2-T/eta` and its conjugate. The four
half-trace radicals at one n branch are

```math
q,\ \widetilde q,\ -q,\ -\widetilde q.
```

Let r0 fix K and j, send eta to -eta, and cycle these four radicals
in the displayed order. Its square negates q and its fourth power
is the identity. The analogous r1 acts at the other n branch.
They commute. Let s negate j while fixing eta,eta',q,q'. It reverses
both four-cycles, so `s*r_i*s=r_i^(-1)`.

Independent generators a0,a1 negate sqrt(alpha),sqrt(alpha'). They
commute with these m generators. Finally, the K-conjugation lift tau
exchanges the two branches, fixes j, and has order two. It exchanges
a0,a1 and r0,r1, and commutes with s. Thus

```math
\mathrm{Gal}(L/\mathbf Q)
\cong\bigl(C_2^2\times C_4^2\bigr)\rtimes(C_2\times C_2),\qquad\text{(14)}
```

where s inverts the two C4 factors and tau exchanges the paired
factors. Its order is 256, agreeing with (13). Equivalently, over K
there are two D4 actions sharing the same sign of sqrt(15), together
with the two independent alpha signs. Treating the two D4 fields as
independent would incorrectly double the degree.

An element is described by

```text
(tau_bit, s_bit, alpha_sign_bit_0, alpha_sign_bit_1, k0, k1),
tau_bit,s_bit,alpha_sign_bits in {0,1}, k0,k1 in {0,1,2,3}.
```

On each four-cycle, when tau_bit=0, its action is
`i -> k_j + (-1)^s_bit*i mod4`. On the two alpha radicals it applies
the specified signs. The producer stores the resulting permutations
of twelve radicals and all six generator edges; the validator
independently reconstructs the semidirect multiplication and checks
all 65,536 products.

Every prime outside (6) is unramified in L. The earlier alpha,beta
extensions are unramified there; j adds only primes 2,3,5. Formula (4)
and the c0 norm (7) make mu and its conjugates local units. Each final
polynomial `X^2-unit` has unit discriminant at these odd primes.

## 7. Frobenius classification and exact density

If tau_bit=1, the prime is inert in K and fails. Suppose tau_bit=0.
At branch j, let aj be the alpha sign bit and kj the four-cycle power.
Then:

* alpha is a square exactly when aj=0.
* beta is a square exactly when kj is even.
* If s_bit=1, so (15/p)=-1, an even kj always leaves one m sign square.
* If s_bit=0, an m sign is square exactly when kj=0.

The last two assertions follow either from (5) or from fixed points
of the four-cycle action. Consequently a branch passes exactly when

```math
a_j=0,\qquad k_j\equiv0\pmod2,\qquad
(s\_bit=1\ \text{or}\ k_j=0).\qquad\text{(15)}
```

A prime passes if either conjugate branch passes. The four group
subsets have the following counts:

| K Frobenius | (15/p) | Group elements | Old filter passes | Both-square filter passes |
| --- | :---: | ---: | ---: | ---: |
| split | +1 | 64 | 28 | 15 |
| split | -1 | 64 | 28 | 28 |
| inert | +1 | 64 | 0 | 0 |
| inert | -1 | 64 | 0 | 0 |

For split K and (15/p)=-1, each branch needs two positive characters,
so the seven passing patterns out of sixteen, with four lift choices,
give 28. For split K and (15/p)=+1, each branch requires its alpha
sign to be positive and its C4 element to be the identity. One branch
then passes in eight of the 64 states; inclusion-exclusion over the
two branches gives `8+8-1=15`.

Thus 43 of the 256 group elements pass and 213 fail. The predicate
is invariant under conjugation, verified from the complete group
action and also evident from its intrinsic matching-branch definition.
Chebotarev's theorem gives the exact density (1). Exactly thirteen
additional group elements fail relative to the old filter, all in
the split-K, (15/p)=+1 part, giving the improvement 13/256.

The Frobenius argument uses the coordinates eta and the appropriate
nonzero radical q. It does not require distinct numerical reductions
of all four half-trace radicals. For example T may vanish at a good
prime; then the two trace values coincide, but the character test
and the eta-tagged branch interpretation remain valid.

## 8. Intermediate approaches and limits

The first attempted simplification was to make the m square condition
another independent quadratic character. Equation (5) shows why that
would miscount: the two m signs have product character (15/p), and
the two n branches share that same rational character.

The correct closure uses two dihedral actions with a shared reflection.
The relative-norm proof in Section 5 was needed to exclude a second
possible error, namely an unnoticed intersection with the previous
alpha fields. Separate quartic degrees alone would not prove (13).

The positive/negative m sign cannot be fixed in advance. When
(15/p)=-1 the two signs have opposite square status, so rejecting only
one would incorrectly discard a valid algebraic candidate. Both are
retained in the producer and independently checked.

Passing this filter does not give an integer center, a legal core, or
a Lychrel orbit. The generator-annihilator test remains stronger.
In the same twenty-five frozen large-prime controls, this filter
rejects ten, matching the old `both_square` stage; the full generator
test rejected sixteen. The finite controls are not used to estimate
the density theorem.

## 9. Certificates, independent replay, and budgets

Only the 84 previously checked good primes below 500 and the same
25 certified large primes are replayed. There is no new arbitrary
prime scan. The two additional Lucas certificates prove the fixed
norm factor 8573 through 2143; they are not new search targets.

| Frozen control set | Primes | Old rejections | Both-square rejections | Additional rejections |
| --- | ---: | ---: | ---: | --- |
| Good primes below 500 | 84 | 67 | 72 | 67, 113, 127, 349, 367 |
| Certified large primes | 25 | 9 | 10 | 32938729 |

The producer uses exact pairs in K. The independent validator uses
polynomials modulo the original quadratic in u, reconstructs the
relative-norm identities and all square-class obstructions, rebuilds
the group from its semidirect coordinates, and replays every modular
branch and both m signs. The proof of the degree and the use of
Chebotarev are written arguments; finite computations certify their
algebraic inputs and group counts, not the density theorem by sampling.

The independent replay verifies all 65,536 group products, all 1,536
generator edges, 46 conjugacy classes, 54 recursive nonleaf prime
certificates, 132 split conjugate branches, and 152 signed m matrices.
It explicitly constructs and checks 147 norm-one matrix square roots
using (8), including the n and m coordinates that pass their separate
trace tests. Its modular roots use Cipolla's construction; the
producer uses Tonelli-Shanks.

The complete numerical certificate is
[`joint_torus_square_lifts.json`](../results/joint_torus_square_lifts.json),
and the independent replay report is
[`joint_torus_square_lifts_validation.json`](../results/joint_torus_square_lifts_validation.json).

Run from the repository root:

```sh
python3 scripts/joint_torus_square_lifts.py
python3 scripts/joint_torus_square_lifts_validate.py
```

The frozen checkpoint is `results/guard_checkpoint_verification.json`,
SHA-256
`cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2`.
The validator preserves its 864 non-overview bindings. All old files
remain untouched. No recurrence orbit, offset extension, integer
rectangle, GPU run, or base-1634 trajectory extension is performed.
