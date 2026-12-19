# Exact carry normalization beyond a bounded temporal-period census

## 1. What is proved

This package gives a complete local description of the selected base-122
broad center map, with no temporal-period cutoff in the local statements:

* All 474336 legal columns on the 1952 carry rows are reconstructed.
* Outside 1952 exceptional columns, the inward first and second low carry
  bits equal the corresponding outward high carry bits: A=d and E=f.
  The exceptional source alphabet is exactly {60,121,182}.
* The normalized pending digit r=k+e-f satisfies the exact identity
  y=242-r-r'+123(E-f), including exceptional columns.
* Every positive-period temporal cycle at the first radial pair is a
  closed walk in a completely specified 105-symbol component with 400
  carry-labelled arcs. Its arithmetic reduces to a two-branch affine
  recurrence. This includes all positive temporal periods simultaneously.
* There is no nonconstant real additive conservation law of the form
  V(q')+W(y)=V(q)+W(x) valid on **every legal raw column**. An exact
  2193-row rank witness proves this restricted negative result.
* Any monotone inequality of the same local additive form forces V to
  be constant on a particular 1932-row class, including both exterior
  roots. The corresponding W values agree on all symbols 1,...,241.

The first-interface component is necessary exterior information. Its
closed walks do not imply a second spatial column, a finite center,
or an infinite broad orbit. In particular the period-uniform interface
description does not extend the earlier period-nine spatial theorem to
all periods. Context-dependent potentials, potentials on restricted
reachable columns, and relations involving neighboring rows remain open.

## 2. Maps, row encoding, and the complete raw census

For a retained width n, M=122^n and retained reversal R_n, define

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h),n+1), domain 0<=h<M.

The frozen [recurrent-center derivation](base122-recurrent-centers.md)
gives the following local relation. Write q=(a,d,e,f,k), with four bits
and 0<=k<=121. For a source pair x in 0,...,242 and inward bits A,D,E,F,

    u=x+a-122A, v=x+D-122d,
    low=u+v+e-122E, high=u+v+F-122f.                 (1)

A column is legal exactly when all four intermediate values are digits
0,...,121. Its output and next row are

    y=242-low-k, q'=(A,D,E,F,high).                  (2)

The broad exterior roots are (1,1,0,f,9+f), for f=0,1. Row encoding is

    code(q)=a+2d+4e+8f+16k,

so the root codes are 147 and 171. The complete certificate stores every
legal tuple [code(q),x,code(q'),y], sorted lexicographically, including
columns outside the exterior-reachable row set. There are 474336 distinct
columns. All intermediate digits and outputs are checked independently.
No image-language restriction, middle closure, or temporal period is used
in this census.

The producer computes A and E using division and remainder, then tries
D and F. The validator independently enumerates all sixteen Boolean
inward choices and applies the four literal digit inequalities. Exact
agreement of the full sorted tables establishes both inclusion and
completeness; agreement of totals alone is not used as evidence.

## 3. Why only three source symbols are exceptional

From digit legality,

    A=floor((x+a)/122), d=floor((x+D)/122).

If x is not 121, these two floors agree for every choice of a,D in
{0,1}. Thus A!=d requires x=121. At x=121, legality gives A=a and D=d;
when A!=d, a+d=1 and consequently u+v=121.

Similarly E!=f is possible only if u+v=121: the carries of u+v+e and
u+v+F can differ only at this boundary. If A=d, equation (1) gives

    u+v=2x+a+D-244d.

For this to equal 121, a+D must be odd, hence a+D=1 and
x=60+122d, which is either 60 or 182. If A!=d, the preceding paragraph
already gives x=121. Therefore the exceptional alphabet is contained
in {60,121,182}. Exhaustive enumeration supplies examples and the exact
counts, proving equality:

| x | A differs from d | E differs from f | Complete columns |
| --- | --- | --- | ---: |
| 60 | no | yes | 488 |
| 121 | yes | no | 488 |
| 121 | yes | yes | 488 |
| 182 | no | yes | 488 |

Every exception has u+v=121, so high=121+F-122f is either 0 or 121.
Hence the next pending digit lies at an endpoint. Neither an empty
exceptional alphabet nor a generic-column approximation is justified.
The certificate stores all 1952 exceptional column indices.

## 4. Exact normalized pending digits

Set

    r=k+e-f, r'=high+E-F,       -1<=r,r'<=122.

Subtract the two last equations of (1):

    high-low=F-e+122(E-f).

Substitution into (2), followed by collecting the e,f,E,F terms, gives

    y=242-r-r'+123(E-f).                            (3)

Thus the defect from the simple alternating offset recurrence is an
explicit multiple of 123. Equation (3) is checked on every column,
including the exceptional ones. When A=d and E=f, equation (1) further
reduces to

    high-D-F=2x+a-244d-122f,
    y+D=242-2x-k-a-e+244d+122f.                     (4)

These identities preserve all bit choices. They do not assert that the
single scalar r determines a column or replaces the full carry state.

## 5. A first-interface theorem for every temporal period

Fix any p>=1. A temporal first-interface cycle consists of p root
columns whose symbols satisfy y_t=x_(t+1), with indices modulo p.
The first broad addition requires every x_t>=121. Consequently every
y_t>=121 as well.

At a root, a=d=1, e=0 and k=9+f. The first mismatch A!=d is impossible,
including x=121. The only possible second mismatch has

    x=182, f=1, D=0, E=0, F=1, high=0,
    low=121, k=10, y=111.

It cannot occur in a temporal cycle because no root accepts source 111.
Thus A=1 and E=f throughout every exterior temporal cycle, regardless
of p. Put z=x-121 and z'=y-121. Equations (2) and (4) become

    z'=113-2z+121f-D,
    q'=(1,D,f,F,2z-1+D+F-122f),
    r'=high+E-F=112-z'.                             (5)

The complete exterior relation has 486 raw columns; 450 of them also
have y>=121. The graph on symbols x with these root columns as labelled
arcs has exactly one cyclic strongly connected component: 105 symbols
and 400 labelled arcs. All these arcs are stored as indices into the
complete raw table, so both root branches and all inward F choices
remain inspectable. The producer uses a frozen SCC routine; the validator
uses independent bitset transitive closure to reconstruct the component.

For reference, the component in z coordinates is

    {0,...,112} minus {27,57,58,59,60,73,87,88}.

An arbitrary finite directed closed walk lies in a cyclic SCC, so every
positive-period exterior cycle lies wholly in this component. Conversely,
any closed walk in the labelled component supplies a legal exterior
column for each phase and a tuple of inward carries. This converse stops
after one spatial column. It supplies no next-column compatibility and
no finite-center acceptance.

This first-interface component is consistent with the earlier bounded
[periodic-interface classification](base122-periodic-interfaces.md).
That classification shows that many closed walks admitted here die after
more spatial columns. The first-interface component itself already
appeared in earlier broad-prefix scouts; the present contribution is
its complete standalone reconstruction, normalized algebra, explicit
exception elimination, and unrestricted-period formulation.

## 6. An exact obstruction to raw-column additive conservation laws

Consider arbitrary real lookup functions V on all 1952 carry rows and
W on all 243 symbols. Require the identity

    V(q')+W(y)-V(q)-W(x)=0                          (6)

on every legal raw column. This is an integer homogeneous matrix with
2195 columns. A row has signed coefficients +1 at q' and y, and -1 at
q and x, with row and symbol variables in disjoint index ranges.
Repeated variables are cancelled exactly: for example q'=q contributes
zero. Reducing this signed equation modulo two is precisely the XOR of
its four indexed bits; the loss of signs in GF(2) is legitimate, while
repeated indices still cancel.

The certificate selects 2193 original legal column indices whose matrix
rows are independent over GF(2). The producer selects lowest pivots;
the checker processes the selected rows in reverse order and selects
highest pivots. The witness rows retain full raw-column provenance.
No floating-point rank estimate is used.

Independence over GF(2) implies that some 2193-by-2193 integer minor has
odd determinant. That determinant is also nonzero over the rationals
and reals, so the real rank is at least 2193. On the other hand, the two
vectors

    V(q)=1 for all q, W(x)=0 for all x;
    V(q)=0 for all q, W(x)=1 for all x

are independent solutions of every signed equation. The real nullity
is therefore at least two and the rank at most 2195-2=2193. The rank
is exactly 2193; these two constant vectors span the complete real
kernel. Hence every solution of (6) has V and W separately constant.

The scope “every legal raw column” is essential. This theorem does not
exclude identities on an exterior-reachable subset, on correlated
phase tuples, after image-language restrictions, or with multiple-column
memory. In particular, it is not a theorem that this dynamical system
has no useful invariant.

## 7. What a monotone additive potential is forced to forget

Replace (6) by

    V(q')+W(y)<=V(q)+W(x)                           (7)

on every legal raw column. If q and q' are already known to have equal
V values, a column implies W(y)<=W(x). A directed cycle of these
inequalities forces equality throughout the cycle. Conversely, if W(x)
and W(y) are equal, the column implies V(q')<=V(q), and row cycles force
row equality.

Start with singleton equality classes for rows and symbols. At each
round, build both directed graphs from the current classes, collapse
all SCCs, and propagate the resulting equalities. The full class map
after every round is stored and independently reconstructed. The numbers
of row and symbol classes are

    (1924,124), (565,112), (477,2), (21,2), (21,2).

The last repeated partition establishes stabilization of this particular
propagation procedure. One row class contains 1932 states, including
both roots 147 and 171; the remaining 20 are singletons. The two symbol
classes are {0,242} and {1,...,241}. These are forced equalities for
any potential satisfying (7), not a full solution of the remaining
inequalities or a claim that the final partition is the strongest
possible consequence of them.

For example q=(0,1,0,1,0), code 10, has a legal local self-column with
x=y=121. It belongs to the same forced V class as both exterior roots.
That fixed column does not supply a path from an exterior root: it is
absent from the live root-reachable period-one graph. Nevertheless a
single raw-row lookup potential cannot assign it a different V value
from the roots. More structured potentials can avoid this limitation.

## 8. Failed contraction and retained exploratory checks

The following elimination motivates the normalization and records a
failed route explicitly. On a period-p temporal ring let T shift the
phase index by one; primes denote the next spatial column. Equations
(1)--(2) imply

    x_(t+1)+2x_t = 242-k_t-a_t-e_t+122d_t
                     +122A_t+122E_t-D_t,
    k'_t = 2x_t+a_t+D_t-122A_t-122d_t+F_t-122f_t.

Eliminating x between adjacent temporal phases gives

    (2I+T)k' = 484-2k-2e-244f+T(a-122d-122f)
                +244E+2F+T(D-122A+F).              (8)

The operator 2I+T is invertible for every finite p, because every
eigenvalue of T has modulus one. However the pending-digit linear part
of the spatial transfer is -2(2I+T)^(-1), whose spectral magnitudes are

    2/|2+exp(i theta)|, ranging from 2/3 to 2.

For even p the alternating temporal mode attains magnitude 2; it expands.
Thus the inverse in (8) is not an unconditional contraction argument.
This calculation treats the bit terms as external forcing; it does not
assert that the expanding real mode is realizable by legal digit columns.
The Boolean constraints remain part of the unresolved problem.

Two exploratory checks further delimit easy shortcuts. Unrestricted
row reachability from both roots, allowing every symbol and taking
cumulative unions, gives sizes 2,488,976,1948 and then stabilizes. Only
four nominal row states are eliminated, so this simple alphabet reduction
is small. These counts are exploratory, rather than premises of the
normalization theorem.

Also, inspection of the frozen 16350-vertex adaptive temporal core found
exceptions at inner columns in retained necessary histories. Among
95984 complete retained histories, exception occurrences by zero-based
spatial position were:

| Position | x | A!=d | E!=f | Occurrences |
| --- | ---: | --- | --- | ---: |
| 1 | 60 | no | yes | 34 |
| 1 | 121 | yes | yes | 278 |
| 1 | 121 | yes | no | 314 |
| 1 | 182 | no | yes | 40 |
| 2 | 60 | no | yes | 45 |
| 2 | 121 | yes | yes | 117 |
| 2 | 121 | yes | no | 117 |
| 2 | 182 | no | yes | 81 |

The adaptive words have differing lengths. These counts record a failed
attempt to discard exceptional inner columns using the old temporal
core; they are not realized finite-center counts or a new spatial
extension theorem. The frozen adaptive certificate is preserved and
bound, while the present proof only needs the full local census and
first-interface reconstruction.

No period-ten or period-eleven graph cap was increased or restarted.
Their earlier unfinished runs remain unfinished. This package changes
the algebraic representation and records limits of simple approaches;
it makes no new ordinary Lychrel existence or universal termination claim.

## 9. Verification and frozen preservation

```sh
python3 -B scripts/certify_base122_carry_normal_form.py
python3 -B scripts/validate_base122_carry_normal_form.py
python3 -B -m unittest tests.test_base122_carry_normal_form -v
```

The frozen predecessor is `results/periodic_checkpoint_verification.json`,
SHA-256 `d0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f`.
All 3544 non-overview bindings are preserved. This package creates seven
new files and edits no frozen source, report, artifact, or overview.
The gzip certificate contains complete raw columns, every exceptional
index, the full exterior component, the original rank-witness columns,
and every equality-propagation partition. Source, tests, proof and
frozen prerequisites are hash-bound. The validator imports no new
producer arithmetic, performs independent Boolean enumeration, uses
transitive closure for SCCs, and verifies the rank witness with a
different pivot order. These package commands do not rerun the repository
suite; integration regression is recorded separately.
