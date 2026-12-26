# A certified base-2906 family from variable-base digit constraints

**English** · [简体中文](base2906-smt-family.zh-CN.md) · [Topic index](topics.md)

The bounded variable-base search found a returning core in **base 2906**,
which had not previously been recorded in this repository. A compatible
outer shell now gives explicit ordinary Lychrel numbers in that base:

```math
T_{2906}^4(A_k)=A_{k+1}\qquad(k\ge1).
```

The first seed has 3740 base-2906 digits, or 12950 digits in its decimal
encoding. The decimal encoding is the same integer, not a statement about
decimal reversal. No literature novelty or globally shortest seed is
claimed. The minimum core width 15 concerns the specific four-half-step
return equation; its independent breadth-first audit covers 232 states
and 306 edges.

## 1. Exact variable-base constraints

The [base bound](quantitative-core-base-bounds.md) makes the search domain
finite at any fixed core width n. We retain all fixed-width zeros and
seek four words W,Z,F,Y of lengths n,n+1,n+1,n+2. Their required fifth
word is `(b-1) W 0`, most significant first.

For the following equations use least-significant-first digits. A raw
half-step from x of width n to z of width n+1 is encoded by carry bits
c1,...,cn:

```math
\begin{aligned}
x_0+b&=z_0+b c_1+1,\\
x_i+x_{n-i}+c_i&=z_i+b c_{i+1},&&1\le i<n,\\
x_0+c_n&=z_n+1.
\end{aligned} \qquad\text{(1)}
```

These are the columns of
`x+b*R_n(x)+b-1-b^n`. Moving the two subtractions to the opposite
sides keeps all encoded quantities nonnegative. The last equality
enforces zero final carry, including the lower domain bound.
An ordinary incremented half-step of width m is

```math
z_i+z_{m-1-i}+d_i=f_i+b d_{i+1},\qquad
d_0=1,\quad d_m=0. \qquad\text{(2)}
```

Every digit has the explicit domain [0,b-1]. Apply (1),(2),(1),(2)
in order, with final digits `[0]+W+[b-1]` in least-first order.
Consequently every solution gives exactly the defining four integer
equations with all intermediate widths valid. Conversely each valid
return supplies those digits and binary carries. This is an exact
finite-width model, not a relaxation of the center conditions.

The base is constrained by `b>=2`, `b=2 (mod 4)`, and the strict
analytic width bound. The integer encoding uses Boolean carries and
`ite(carry,b,0)` in place of multiplication of two unknown integers,
so the formula lies in quantifier-free linear integer arithmetic.
The optional bit-vector encoding uses `bit_length(bound)+2` bits.
Each side of a column equation is at most 2b; the range is therefore
strictly below the bit-vector modulus. There is no modular wraparound.
Irrelevant excluded bases outside the requested interval are omitted
from the bit-vector assertions so their constants cannot alias a base
inside the interval.

The optional solver backend uses system libz3 through ctypes. Positive
models are independently checked with unrestricted integer arithmetic.
An `unknown` or process timeout is not an exclusion; no negative solver
result in this investigation supplies an all-width theorem.

## 2. Search record and the shorter source

The [initial record](../results/bounded_core_smt_initial_exploration.json)
contains six queries: widths 12,14,16, each in integer and bit-vector
arithmetic. They excluded the fifteen previously recorded accepting core
bases and used the full analytic base intervals. Each solver had a
15-second timeout and a separate 20-second process cap. Five queries
returned `unknown`. The width-16 integer query returned `sat` in about
13.87 seconds with base 2906.

Its most-significant-first word was

```text
[1453,1816,1905,1385,28,18,2846,814,
 813,2845,18,28,1386,1906,1815,1453]
```

Its next core image has one outer `(2905,0)` pair. Removing exactly
that pair gives a width-15 source W. Directly checking all four
half-steps, without trusting inverse normalization or the solver,
gives the complete chain:

```text
W = [726,1634,771,2827,93,2821,1507,352,
     1507,2821,92,2827,771,1634,727]
Z = [726,2360,2406,693,14,9,1422,1859,
     1860,1423,9,14,692,2405,2361,726]
F = [1453,1816,1905,1385,28,18,2846,814,
     813,2845,18,28,1386,1906,1815,1453]
Y = [1453,363,817,385,1413,46,2864,753,1629,
     753,2863,46,1414,386,817,363,1452]
```

The last half-step is exactly `2905 W 0`. The four lengths are
15,16,16,17, and every displayed digit is in range. The solver's
width-16 word is F in this shorter chain.

A separate breadth-first search in base 2906 finds the same shortest
W. Its retained prefix is independently rebuilt by enumerating all
256 new-carry choices at each state; it verifies 232 states, 306 edges,
the exact path, and the absence of a shorter accepted word. This is
a shortest-core result in this architecture, not a seed-minimality claim.

Two [follow-up queries](../results/bounded_core_smt_followup_exploration.json)
at widths 20 and 24, bases 2002 through 100000, excluded 2906 as well.
Both returned `unknown` after 20 seconds, under separate 25-second
process caps. They neither exclude other accepting bases nor establish
complete classification at any of these widths.

## 3. A fully specified outer word

The outer arithmetic modulus is 5819. Direct modular enumeration gives

```math
\mathrm{ord}_{5819}(-2)=2530,\quad
(-2)^{668}=3\pmod{5819},\quad -1\notin\langle-2\rangle.
```

The established outer criterion therefore gives minimum prefix width
`2530-668=1862`. The following finite recurrence specifies its complete
digit word U without abbreviating its definition. Start

```math
(d_0,e_0,c_0)=(726,0,0),
```

and for j=0,...,1858 set

```math
(d_{j+1},e_{j+1},c_{j+1})=
\left(1453(1+c_j)-e_j-\left\lceil d_j/2\right\rceil,
      c_j,1-(d_j\bmod2)\right).
```

Then, most significant first,

```math
U=[1,d_{1859},d_{1858},\ldots,d_0,1452]. \qquad\text{(3)}
```

The scalar encodings `2d_j+4e_j-c_j` are 1860 distinct valid states,
starting at 1452 and first reaching 5810 at the last state. The
independent validator reconstructs (3), checks the whole scalar path,
and checks the modular order and logarithm above. The full U array
and all other word arrays are also stored in the
[family artifact](../results/base2906_shell_family.json).

Let b=2906, a=1862, C=`b^(a-1)`, D=`b^a`, and u=value(U).
Define

```math
p=D+C-1-u,\quad
v=R_{a-1}((p-u-1)/b),\quad t=v+R_a(u). \qquad\text{(4)}
```

The quotient is an integer in [0,C). Let V,P,Q be the fixed-width
words for v,p,t, of lengths a-1,a,a. All four outer identities hold:

```math
p=u+1+bR_{a-1}(v),\quad t=v+R_a(u),\quad
p+R_a(t)+1=b(u+1),\quad R_a(p)+R_a(u)=D. \qquad\text{(5)}
```

The endpoint digits are `(U[0],V[-1])=(1,2903)` and
`(P[0],Q[-1])=(2905,2904)`.

## 4. The all-parameter word proof

Put M=2905. For every integer k>=1 define

```math
\begin{aligned}
A_k&=UM^kW0^kV, & H_k&=P0^{k-1}ZM^{k-1}Q,\\
C_k&=UM^kF0^kV, & J_k&=P0^{k-1}YM^{k-1}Q.
\end{aligned} \qquad\text{(6)}
```

For completeness, the intermediate algebra uses q=`b^k`. For a core
word X of width m and value x and its raw half-step Z_x of value z,
the value/reversal coefficient triples in descending powers of q are

| Word | Coefficients of q^2, q, 1 |
| --- | --- |
| `U M^k X 0^k V` | `((u+1)b^m C, (x-b^m)C, v)` |
| Its reversal | `(R(V)b^(m+1)C, (R(X)+1)bC, R(U)-D)` |
| `P 0^(k-1) Z_x M^(k-1) Q` | `(p b^m C, (z+1)C, t-D)` |
| Its reversal | `((R(Q)+1)b^m C, (R(Z_x)-b^(m+1))C, R(P))` |

Each reversal retains the word's specified width. Adding the first two
rows and using (5) yields the third. Adding the last two and using
the incremented core half-step gives the next even phase. Apply this
with `(X,Z_x)=(W,Z)` and then `(F,Y)`. The closure `Phi^2(W)=M W 0`
multiplies the initial q^2 and q coefficients by b^2 and b respectively,
so the final polynomial is exactly A_(k+1). These are coefficient
identities, not interpolated finite samples.

All run lengths in (6) are nonnegative on the single domain k>=1.
All four words are canonical and have unequal endpoints as specified
after (5). Therefore every step is nonpalindromic and the four identities
iterate for all time. Each A_k is Lychrel in base 2906.

The seed width is `3738+2k`, starting at 3740. Its complete digit array
and decimal integer are stored in the artifact. The general polynomial
engine independently certifies the same cycle at its more conservative
sufficient threshold k>=1878. That engine threshold does not replace
the direct word proof's k>=1 domain.

## 5. Validation and reproduction

The [independent validator](../scripts/validate_base2906_family.py)
checks the scalar and modular outer construction, all four outer
identities, all four core half-steps, eight exact value/reversal
coefficient triples, all four coefficient-return identities, and
16 ordinary digit-column transitions at k=1,2,7,25. It independently
rebuilds the shortest-core search with the older 256-carry oracle.
The all-parameter proof is the literal domain and coefficient argument
in Section 4, supported by those exact identities.

```bash
python3 scripts/search_core_return_bases.py --min-base 2906 --max-base 2906 \
  --output results/base2906_core_search.json
python3 scripts/certify_base2906_family.py
python3 scripts/validate_base2906_family.py
python3 scripts/validate_bounded_core_smt.py
python3 -m unittest tests.test_base2906_smt_family -v
# Optional rediscovery with system libz3; writes a separate reproduction record:
python3 scripts/probe_bounded_core_bases.py
```

The [SMT audit](../results/bounded_core_smt_validation.json) reconstructs
all eight original formulas and checks the positive model by integer
half-steps. Their exact formula text and hashes are retained in the
[compressed query record](../results/bounded_core_smt_queries.json.gz).
The optional rediscovery command has finite time limits and may return
`unknown`; it does not overwrite the initial discovery record.

An independent review found that the first positive-model validator
checked the interval and excluded bases but omitted the optional
`fixed_base` equality. The saved discovery had `fixed_base=None`, so
its arithmetic conclusion was unaffected. The validator now also binds
every normalized query field to the specification and checks the fixed
base explicitly. Corrupted metadata and a model for the wrong requested
base are regression controls; see the
[review record](base2906-independent-review.md).

The search and certificate generators save explicit fixed-width words;
the positive proof requires no SMT solver. The repository's earlier
complete base survey ends at 2000, so the base-2906 result does not
contradict that classification. No claim of completeness between 2000
and 2906, or of an infinite set of accepting bases, follows here.
