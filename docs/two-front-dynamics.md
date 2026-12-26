# Exact dynamics for two growing digit runs

**English** · [简体中文](two-front-dynamics.zh-CN.md) · [Topic index](topics.md)

This note develops a direct state description for words of the form

```math
U\,a^{k+r}\,V\,c^{k+s}\,Z,
```

where U, V, and Z are fixed words, the two run lengths grow together, and
the suffix Z is retained. The main results are an exact quadratic
coefficient formula, a restriction on the run digits in a closed cycle,
and an explicit reversal map on three integer coefficients. They provide
search conditions and proof obligations; they do not establish a new
Lychrel number or claim mathematical novelty.

The published Seal constructions in bases 11, 17, and 26 are controls.
Their provenance and existing certificates are in
[the reference proofs](reference-proofs.md) and
[`results/known_examples.json`](../results/known_examples.json).

## 1. Exact coefficients for arbitrary run digits

Fix a base $b\ge2$. Let U be a nonempty word with a nonzero first
digit. Let V and Z be fixed words, possibly empty; leading zeros within
V or Z are retained. Denote their values by $u,v,z$, their widths by
$\lambda,\mu,\nu$, and their fixed-width reversed values by
$\bar u,\bar v,\bar z$. Put

```math
\alpha=\frac a{b-1},\qquad \gamma=\frac c{b-1},\qquad q=b^k.
```

Initially take integer offsets $r,s\ge0$ and $k\ge0$. For

```math
N_k=\mathrm{value}(U\,a^{k+r}\,V\,c^{k+s}\,Z),
```

the exact value is $Aq^2+Bq+C$, where

```math
\boxed{
\begin{aligned}
A&=b^{\mu+\nu+r+s}(u+\alpha),\\
B&=b^{\nu+s}(v-b^\mu\alpha+\gamma),\\
C&=z-b^\nu\gamma.
\end{aligned}} \qquad\text{(1)}
```

Reversal gives the full-width word
$\mathrm{rev}(Z)c^{k+s}\mathrm{rev}(V)a^{k+r}\mathrm{rev}(U)$.
Its leading zeros contribute zero numerically and must still retain their
place widths during the calculation. Thus

```math
\boxed{
\begin{aligned}
A_R&=b^{\mu+\lambda+r+s}(\bar z+\gamma),\\
B_R&=b^{\lambda+r}(\bar v-b^\mu\gamma+\alpha),\\
C_R&=\bar u-b^\lambda\alpha.
\end{aligned}} \qquad\text{(2)}
```

Equations (1) and (2) follow by repeatedly applying
$`\mathrm{value}(XY)=b^{|Y|}\mathrm{value}(X)+\mathrm{value}(Y)`$
and $\mathrm{value}(a^j)=a(b^j-1)/(b-1)$. For example, after
appending the first run to U the value is
$(u+\alpha)b^{k+r}-\alpha$. Appending V, the second run, and Z
then produces exactly the three terms in (1).

One reverse-and-add step adds the two coefficient triples. This calculation
retains all suffix information; setting $C=0$ would discard many useful
families. When $`a,c\in\{0,b-1\}`$, all six coefficients are integers.
Negative offsets can be accommodated by replacing $k$ with $k+K$
for a large enough fixed K; this gives nonnegative new offsets and an
explicit new minimum parameter.

## 2. A restriction on closed cycles with different growing runs

The distinction between fixed words and growing interiors is essential.
Far enough from the finite ends of either growing run, its reflected
position lies in the other run. Their digit-pair sum is the constant

```math
t=a+c.
```

For an incoming carry $`\varepsilon\in\{0,1\}`$, the outgoing carry
and output digit are

```math
\varepsilon'=\left\lfloor\frac{t+\varepsilon}b\right\rfloor,
\qquad d=t+\varepsilon-b\varepsilon'.
```

Consequently:

| Pair sum | Carries in a sufficiently deep run interior | Interior output digit |
| --- | --- | --- |
| $t\le b-2$ | Forced to zero after one position | $t$, in both runs |
| $t=b-1$ | Incoming carry propagates | $b-1$ if carry is zero; zero if it is one |
| $t\ge b$ | Forced to one after one position | $t-b+1$, in both runs |

The reflected growing intervals may be offset by the fixed widths and by
$r-s$. Removing a fixed number of positions from their ends leaves
arbitrarily long paired interiors as $k$ increases. The table therefore
applies to the growing digits in any successor description with the same
two-run growth pattern; finite boundary changes do not affect the argument.

**Proposition.** Consider a finite, closed cycle of such two-run families,
with fixed finite words and offsets in each phase, and with a return
$k\mapsto k+g$, $g\ge0$. If at least one phase has different
digits in its two growing interiors, then every phase has different
interior digits, and those digits are exactly zero and $b-1$, in
one of the two orders.

**Proof.** The table shows that any successor with different interior digits
must use $`\{0,b-1\}`$. Every phase has a predecessor in the cycle;
for the first phase the predecessor identity covers an unbounded tail of
parameters, which is enough to determine its growing digits. Thus every
different-digit phase uses this pair. A successor of that pair either
again has different digits or has equal digits, both zero or both
$b-1$. Equal zero interiors remain zero at every following step;
equal $b-1$ interiors remain $b-1$. Either equal case would make
a return to a different-digit phase impossible. Hence all phases have
different extreme digits. This argument applies to odd and even bases.

This is a restriction on the specified two-run class, not on all digit
languages or all Lychrel trajectories. In particular, it does not cover
three or more growing runs, longer repeating blocks, or fixed portions
whose lengths grow without a bounded phase description.

### The separate equal-interior possibility

If both growing interiors have the same digit d, the table gives

```math
d'=
\begin{cases}
2d,&2d\le b-2,\\
2d-(b-1),&2d\ge b.
\end{cases}
```

At $2d=b-1$, possible only in an odd base, the output interiors are
zero or $b-1$, depending on the carries. Thus a cycle consisting
entirely of equal, nonextreme interior digits must avoid this boundary,
and necessarily satisfies

```math
d_j\equiv2^j d_0\pmod{b-1},\qquad
(2^p-1)d_0\equiv0\pmod{b-1} \qquad\text{(3)}
```

for a period p. If $b-1=2^h m$ with m odd, the latter congruence
requires $2^h\mid d_0$. These conditions concern only the bulk
digits. They do not establish closure of the finite words or exclude
palindromes.

## 3. Reversal directly from three integer coefficients

The proposition motivates a direct integer-coefficient search for cycles
with different growing runs. It is possible to compute a reversal without
first guessing or fitting U, V, and Z.

Let

```math
N(q)=Aq^2+Bq+C,\qquad A,B,C\in\mathbb Z,\quad A>0,\quad q=b^k.
```

Define two borrow bits and a normalized high block:

```math
e=\mathbf 1_{C<0},\quad D=B-e,\quad
f=\mathbf 1_{D<0},\quad H=A-f. \qquad\text{(4)}
```

For this version of the map, require

```math
H\ge1,\qquad q>\max\{|C|,|D|\}. \qquad\text{(5)}
```

The bounds are sufficient and deliberately simple; they need not be the
smallest possible bounds. They give the exact base-q block decomposition

```math
N(q)=Hq^2+(D+fq)q+(C+eq), \qquad\text{(6)}
```

where both low blocks lie in $`\{0,\ldots,q-1\}`$. H supplies the
nonzero leading block. The canonical base-b length is therefore
$2k+\mathrm{len}_b(H)$.

For a nonnegative integer x, let $\ell_b(x)$ be its digit length,
with $\ell_b(0)=0$, and put

```math
\rho_b(x)=\frac{R_b(x)}{b^{\ell_b(x)}},\qquad \rho_b(0)=0.
```

Extend this finite reversal fraction to signed integers by

```math
\sigma_b(x)=
\begin{cases}
\rho_b(x),&x\ge0,\\
1-\rho_b(-x-1),&x<0.
\end{cases} \qquad\text{(7)}
```

No reversal of a negative numeral is intended. The negative branch encodes
a complement of a padded nonnegative word.

### Fixed-width reversal lemma

If $`q=b^k>|x|`$, reversing the k-digit block
$`x+q\mathbf 1_{x<0}`$ gives

```math
\mathrm{rev}_k(x+q\mathbf 1_{x<0})
=q\sigma_b(x)-\mathbf 1_{x<0}. \qquad\text{(8)}
```

For $x\ge0$, pad the digits of x with initial zeros; reversal
places the padding at the end and multiplies $R_b(x)$ by
$b^{k-\ell_b(x)}$. For $`x<0`$, write

```math
q+x=(q-1)-(-x-1).
```

Its k-digit word is the digitwise complement of the padded word for
$-x-1$. Reversal commutes with digitwise complementation, so its
value is $(q-1)-q\rho_b(-x-1)$. This proves (8), including
$x=-1$.

### The exact coefficient map

Put $h=\ell_b(H)$. Reverse the three blocks in (6), preserving the
width k of each low block. Applying (8) twice gives

```math
\begin{aligned}
R_b(N(q))
&=(q\sigma_b(C)-e)b^h q
 +(q\sigma_b(D)-f)b^h+R_b(H)\\
&=A_Rq^2+B_Rq+C_R,
\end{aligned}
```

with

```math
\boxed{
\begin{aligned}
A_R&=b^h\sigma_b(C),\\
B_R&=b^h\bigl(\sigma_b(D)-e\bigr),\\
C_R&=R_b(H)-b^h f.
\end{aligned}} \qquad\text{(9)}
```

Thus the direct successor map is

```math
(A,B,C)\longmapsto(A+A_R,\ B+B_R,\ C+C_R). \qquad\text{(10)}
```

Every step of the derivation is an identity on the entire domain (5).
Three sampled reversals or interpolation are not used.

### Exactly how the boundary and middle interact

In (9), the update of the outer coefficients $(A,C)$ depends on B
only through the bit $`f=\mathbf 1_{B-e<0}`$. The middle-coefficient
update depends on the outer coefficients through e and h. This gives
a useful separation for search:

- A proposed outer-coefficient path fixes e and h.
- A proposed sign f fixes H and the outer update.
- The middle coefficient must then follow its own exact reversal update
  and satisfy the proposed sign at every step.

Finding an outer path alone is insufficient. The middle path can fail its
sign condition or fail to close even when the outer coefficients repeat
up to the required scaling. The three coefficients and these two borrow
bits are a finite-dimensional state, not a proved finite state space:
their integer magnitudes need not remain bounded.

### Integrality and changes of parameter origin

Although the input coefficients in (9) are integers, $A_R$ and
$B_R$ can have denominators that are powers of b. For example,
in base ten $N(q)=q^2+12345$, with $`q>12345`$, has reversal

```math
R_{10}(N(q))=\frac{54321}{10^4}q^2+1.
```

Rounding these coefficients would corrupt the dynamics. Retain exact
rationals. To apply the integer version again, choose an integer t such
that replacing $q=b^t Q$ makes $A b^{2t}$ and $B b^t$
integers. The constant coefficient stays integral. A larger t also makes
the positive leading coefficient large enough that $H\ge1$.
Record the changed lower bound on the original k explicitly.

This operation preserves a finite symbolic path for all sufficiently large
k. Repeatedly increasing its required k while exploring an infinite path
does not prove a result for any one fixed seed. A finite closed path with
a single proved lower bound is what permits induction.

## 4. Conditions that turn a coefficient loop into a proof

Suppose a proposed sequence has coefficient triples $`(A_j,B_j,C_j)`$
for $`0\le j<p`$, with each reversal derived on an explicit domain
$q=b^k$, $k\ge K$. After any rational rescaling, all triples
must use one consistent q. Sufficient conditions for a growing family are:

1. Each phase is a positive integer with a valid canonical reversal for
   every $k\ge K$, as established by (5) or another explicit digit proof.
2. Each coefficient sum from (10) is the next phase's triple, except at
   the final step, where it is
   $`(b^{2g}A_0,b^gB_0,C_0)`$ for a fixed integer $g\ge1$.
3. Every phase differs from its reversal for every $k\ge K$.

The last condition can be checked using

```math
\Delta_j(q)=(A_j-A_{R,j})q^2+(B_j-B_{R,j})q+(C_j-C_{R,j}).
```

If this polynomial is identically zero, that phase is palindromic on its
entire validity domain and the proposed certificate fails. Otherwise, an
exact root calculation or a proved root bound excludes all allowed
$q=b^k$. For example, if $`a_dq^d+\cdots+a_0`$ is the nonzero
polynomial after dropping leading zeros, every complex root has modulus
at most $`1+\max_{i<d}|a_i/a_d|`$. A strict lower bound on q larger
than this quantity therefore suffices. A nonzero constant has no roots.

Take a common K covering all phase bounds. The last transition replaces
q by $b^gq$, so all later parameters continue to satisfy those same
bounds. Induction then proves an infinite nonpalindromic family. A claimed
smaller seed additionally requires a complete nonpalindromic entry path.

The return scale is a necessary check: equality of constant terms or of
normalized leading coefficients alone is not enough. A literal return
with $g=0$ cannot describe a positive orbit, since
$`T_b(n)=n+R_b(n)>n`$. Also, a cycle adding $2g$ digits requires
at least $2g$ additions, since one addition increases length by at most
one.

## 5. Published controls, summarized from their JSON phases

The following table is a compact transcription of all variable runs in
the stored controls. Each row denotes
$U a^{m+r}V c^{m+s}Z$, $m\ge0$. The last column gives the fixed
widths $`(|U|,|V|,|Z|)`$; the complete fixed digit words remain in the
linked JSON. Digit `A` is ten, `G` is sixteen, and `P` is twenty-five.

| Base | Phase | $a,r$ | $c,s$ | Fixed widths |
| --- | --- | --- | --- | --- |
| 11 | 0 | A, 2 | 0, 2 | (7, 41, 6) |
| 11 | 1 | 0, 2 | A, 1 | (7, 41, 7) |
| 11 | 2 | A, 1 | 0, 1 | (7, 42, 7) |
| 11 | 3 | A, 2 | 0, 2 | (7, 42, 6) |
| 11 | 4 | 0, 1 | A, 1 | (7, 43, 7) |
| 11 | 5 | A, 1 | 0, 1 | (7, 43, 7) |
| 17 | 0 | 0, 4 | G, 4 | (28, 19, 27) |
| 17 | 1 | G, 4 | 0, 4 | (29, 19, 27) |
| 17 | 2 | 0, 2 | G, 2 | (29, 21, 29) |
| 17 | 3 | 0, 2 | G, 2 | (29, 21, 29) |
| 17 | 4 | 0, 2 | G, 2 | (29, 21, 29) |
| 17 | 5 | 0, 2 | G, 2 | (29, 21, 29) |
| 26 | 0 | P, 3 | 0, 3 | (8, 3, 7) |
| 26 | 1 | 0, 2 | P, 2 | (8, 4, 8) |
| 26 | 2 | P, 3 | 0, 3 | (8, 4, 7) |
| 26 | 3 | 0, 2 | P, 2 | (8, 5, 8) |

All three families conform to the distinct-interior proposition. Their
structural periods are 6, 6, and 4; every full period replaces m by m+1.

Equation (9), applied directly to the stored integer coefficients, exactly
reproduced all **16** stored reversal polynomials. The sufficient thresholds
from (5), when $q=b^m$, are conservative:

| Base | Borrow pairs $(e,f)$, by phase | Sufficient minimum m, by phase |
| --- | --- | --- |
| 11 | (0,1), (1,0), (0,1), (0,1), (1,0), (0,1) | 49, 49, 50, 50, 51, 51 |
| 17 | (1,0), (0,1), (1,0), (1,0), (1,0), (1,0) | 50, 50, 52, 52, 52, 52 |
| 26 | (0,1), (1,0), (0,1), (1,0) | 13, 14, 14, 15 |

These thresholds are sufficient for the general three-block derivation;
they are not new restrictions on the published families. Their original
word certificates already establish all $m\ge0$.

### The short outer loops are not full family loops

In the base-26 control, the constant coefficients alternate between

```math
4079821041\quad\text{and}\quad-106383366468.
```

The leading coefficients satisfy $`A_2=26A_0`$ and $`A_3=26A_1`$.
The reversal constant terms alternate between $-110463187509$ and
$110463187509$. These identities explain the two-phase outer pattern.
However, its middle word changes from `6E7` to `DGFD` and the other phase's
middle word changes from `6KL6` to `D373C`. The full coefficient loop takes
four phases and then has the required scaling
$(A,B,C)\mapsto(26^2A,26B,C)$.

Similarly, the base-11 constant coefficients have a three-phase pattern

```math
1394208,\quad-4526904,\quad10448004,
```

and $`A_{j+3}=11A_j`$ for $j=0,1,2$. The middle coefficients still
require all six phases before the full return scale is obtained. These
controls illustrate why a boundary-only search needs a separate exact
middle-coefficient consistency check.

## 6. Reproducible exact checks

The command below implements (9) using ordinary Python integers and
`Fraction`, independently of the project's digit arithmetic. It compares
every stored control reversal and all successor identities, then checks
49,555 additional coefficient cases at three allowed values of q each.
Among those cases, 16,832 have a genuinely fractional reversal coefficient;
these guard against an accidental integrality assumption.

```bash
python3 - <<'PY'
import json
from fractions import Fraction

def digits(n, b):
    result = []
    while n:
        n, d = divmod(n,b)
        result.append(d)
    return result[::-1]

def rev(n, b):
    value = 0
    for d in digits(n,b)[::-1]:
        value = value*b+d
    return value

def sigma(x, b):
    if x >= 0:
        return Fraction(rev(x,b), b**len(digits(x,b)))
    return 1-sigma(-x-1,b)

def reverse_coeff(A, B, C, b):
    e = int(C < 0)
    D = B-e
    f = int(D < 0)
    H = A-f
    assert H >= 1
    power = b**len(digits(H,b))
    return (power*sigma(C,b), power*(sigma(D,b)-e), rev(H,b)-power*f)

def triple(serialized):
    items = {item['power']: Fraction(item['coefficient']) for item in serialized}
    return tuple(items.get(i, Fraction(0)) for i in (2,1,0))

controls = json.load(open('results/known_examples.json'))['known_examples']
phases_checked = 0
for example in controls:
    b = example['base']
    if b not in (11,17,26):
        continue
    checks = example['certificate']['phase_checks']
    for j, check in enumerate(checks):
        P = triple(check['polynomial'])
        assert all(v.denominator == 1 for v in P)
        R = reverse_coeff(*(int(v) for v in P), b)
        assert R == triple(check['reverse_polynomial'])
        if j+1 < len(checks):
            target = triple(checks[j+1]['polynomial'])
        else:
            first = triple(checks[0]['polynomial'])
            target = (first[0]*b*b,first[1]*b,first[2])
        assert tuple(x+y for x,y in zip(P,R)) == target
        phases_checked += 1
print('Control phase reversals and transitions:', phases_checked)

cases = fractional = 0
for b in range(2,13):
    for A in (1,2,b,b+1,b*b+1):
        for B in range(-2*b,2*b+1):
            for C in range(-2*b,2*b+1):
                D = B-int(C < 0)
                if A-int(D < 0) < 1:
                    continue
                R = reverse_coeff(A,B,C,b)
                fractional += any(getattr(x,'denominator',1) > 1 for x in R)
                q = 1
                while q <= max(abs(C),abs(D)):
                    q *= b
                for shift in (0,1,3):
                    Q = q*b**shift
                    n = A*Q*Q+B*Q+C
                    assert rev(n,b) == R[0]*Q*Q+R[1]*Q+R[2]
                cases += 1
print('Coefficient cases:', cases, 'fractional reversals:', fractional)
PY
```

On 2026-10-19 a further independent digit check exercised the bulk table
in 1,947 cases: all pairs $(a,c)$ in bases 2 through 12, with run
length 24 and three choices of fixed boundary/core words. It used
$(U,V,Z)=(1,0,0)$, $((b-1)(b-1),b-1,(b-1)0(b-1))$, and
$(10(b-1),1(b-1)0(b-1),(b-1)1)$; every symbol in these tuples
denotes a digit word. After a direct integer reverse-and-add, the middle
digit of each growing run satisfied the table, including all cases where
the two output interiors differed. This finite check corroborates the
carry argument; it does not replace its universal proof.

## 7. Consequences for the next search

For closed two-front families with different run digits, there is no need
to enumerate arbitrary run-digit pairs: Section 2 proves that only the
two orders of zero and the maximum digit are possible. Search the full
finite ends and core, or search their exact integer coefficient triples.

The coefficient map separates the outer update from the middle update
except for two borrow bits. This permits pruning candidate outer paths
before investing in a long middle-core search. A surviving path still
needs the full middle identity, a common parameter bound, exact return
scaling, and nonpalindromicity at every phase. The published controls
show that nonzero constant terms and richer finite boundaries are natural
parts of such a search.
