# Exact continuation beyond the power-of-two boundary

**English** · [简体中文](nonpower-boundaries.zh-CN.md) · [Topic index](topics.md)

This note extends the algebra in [the power-of-two construction](power-of-two-family.md)
to arbitrary bases. It determines exactly what happens when repeated doubling
overshoots the required carry boundary. The overshoot has an explicit canonical
digit word and an exact next-step formula; it is not an undefined or failed
addition. In bases 6, 10, and 12, one further step still has two growing runs,
with a larger fixed core.

These are finite-step identities, not new Lychrel certificates. In particular,
some members of the original family reach palindromes in these bases. No claim
of mathematical novelty is made.

## 1. Notation

Fix an integer base $b\ge2$, $k\ge2$, $q=b^k$, and $C=b+1$.
All words are most significant digit first; exponents on words mean repetition.
The symbols below have the same meaning as in the power-of-two note:

```math
\begin{aligned}
A_k&=C(b^3q^2-bq),&D_k&=C(b^4q^2-bq),\\
X&=C(b^3q^2-bCq+1),&E&=C(b^3q-b),\\
J&=b(b^2-1)q,\\
Y&=C(b^4q^2-b(b^2+1)q+1),&F&=C(b^4q-b).
\end{aligned}
```

The canonical words for $`A_k,D_k`$ remain valid in every base:

```math
A_k=10(b-1)^k[b-2,b-1]0^{k+1},\qquad
D_k=10(b-1)^{k+1}[b-2,b-1]0^{k+1}.
```

Write $R_b$ for numerical digit reversal and $`T_b(n)=n+R_b(n)`$.
The elementary identities $`T_b(A_k)=X+E`$ and $`T_b(D_k)=Y+F`$
do not require the base to be a power of two.

## 2. Normalize the entire P range

For every integer $1\le t\le b-1$, put

```math
e=\left\lfloor\frac{2t}{b}\right\rfloor\in\{0,1\}.
```

Define the canonical word

```math
\widehat P_{k,t}=[t,t]0^{k-1}
[b-t-e,\ b-1-2t+be,\ b-1-t]
(b-1)^{k-1}[t-1,t]. \qquad\text{(1)}
```

All digits in (1) belong to $`\{0,\ldots,b-1\}`$. For $e=0$
this is the original P word. For $e=1$, borrowing one unit from
the first central digit replaces the temporary signed triple

```math
[b-t,b-1-2t,b-1-t]
```

by the valid triple in (1). The borrow does not change its integer value.
Reversal changes its value by $e(b^2-1)$: increasing the middle digit
by $be$ contributes $b^2e$, and decreasing the original first digit
by $e$ contributes $-e$ after reversal. The remaining suffix in the
reversed full word has width $k+1$, giving the multiplier $bq$.
Consequently

```math
\widehat P_{k,t}=tX+E,\qquad
R_b(\widehat P_{k,t})=tX+eJ. \qquad\text{(2)}
```

This includes $`H_k=\widehat P_{k,b/2}`$ when $b$ is even.
Using $bX+E+J=D_k$, the exact transition is

```math
T_b(\widehat P_{k,t})=
\begin{cases}
\widehat P_{k,2t},&2t<b,\\
D_k+(2t-b)X,&2t\ge b.
\end{cases} \qquad\text{(3)}
```

Every word (1) is nonpalindromic: its second digit is $t$, whereas
its penultimate digit is $t-1$. Formula (3) distinguishes the exact
boundary $2t=b$ from the overshoot $`2t>b`$.

## 3. A canonical word for the P overshoot

For $1\le u\le b-2$, define

```math
W_{k,u}=D_k+uX,\qquad
f=\left\lfloor\frac{2u+1}{b}\right\rfloor\in\{0,1\}.
```

Then

```math
\boxed{
W_{k,u}=[1,u+1,u-1](b-1)^{k-1}
[b-1-u-f,\ b-2-2u+bf,\ b-1-u]
0^{k-1}[u,u].} \qquad\text{(4)}
```

The case $u=0$ is $D_k$ and must be kept separate: substituting
zero into (4) would create a negative digit in the initial triple.

### Derivation of the new central triple

Expanding the polynomial gives

```math
W_{k,u}=Cb^3(b+u)q^2-Cb(1+uC)q+uC. \qquad\text{(5)}
```

The initial triple $`[1,u+1,u-1]`$ has value $C(b+u)-1$.
Appending the maximum-digit run, an unknown three-digit middle block of
value $M$, the zero run, and $`[u,u]`$, gives

```math
Cb^3(b+u)q^2+bq(M-b^3)+uC.
```

Comparison with (5) requires

```math
M=b^3-C-uC^2
  =b^3-ub^2-(2u+1)b-(u+1). \qquad\text{(6)}
```

Borrowing once to normalize the last digit gives $b-1-u$ and leaves
the middle coefficient $-2u-2$. This requires $1+f$ further borrows,
because $\lceil(2u+2)/b\rceil=1+f$. The resulting digits are exactly
the central triple in (4). Its first digit is nonnegative, including
$u=b-2$; the middle digit is the remainder of $b-2-2u$ modulo $b$.
The bounds on $u$ make the entire word canonical.

### One more exact step

The first and last digits of the central triple differ by $-f$.
Its reversed value is therefore

```math
M^{\mathrm{rev}}=M+f(b^2-1). \qquad\text{(7)}
```

The reversed full word starts with $`[u,u]`$, then the zero run, the
reversed triple, the maximum-digit run, and $`[u-1,u+1,1]`$.
Writing $s=b^{k-1}=q/b$, its value is

```math
\begin{aligned}
R_b(W_{k,u})
&=uCs^2b^6+(M^{\mathrm{rev}}+1)sb^3-b^3
 +(u-1)b^2+(u+1)b+1\\
&=uCb^4q^2+
 \bigl((b+f)(b^2-1)-uC^2\bigr)b^2q
 +C\bigl(ub-(b^2-1)\bigr).
\end{aligned}
\qquad\text{(8)}
```

Adding (5) and (8) gives an exact continuation after the overshoot:

```math
\boxed{
\begin{aligned}
T_b(W_{k,u})={}&Cb^3(b+uC)q^2\\
&+\bigl[-Cb-uC^3b+b^2(b+f)(b^2-1)\bigr]q\\
&+C^2\bigl(u-(b-1)\bigr).
\end{aligned}} \qquad\text{(9)}
```

There is no assumption that the three coefficients in (9) are themselves
digits. The polynomial must be normalized before taking another reversal.
Applying a reversal rule to unnormalized coefficients is invalid.

## 4. The Q boundary has its own exact continuation

The original word

```math
Q_{k,t}=[t,t]0^{k-1}[b-t](b-1-t)^3(b-1)^{k-1}[t-1,t]
```

is canonical for the full range $1\le t\le b-1$, with no central
borrow needed. Its existing algebra remains valid throughout this range:

```math
Q_{k,t}=tY+F,\qquad R_b(Q_{k,t})=tY.
```

Since $bY+F=A_{k+1}$,

```math
T_b(Q_{k,t})=
\begin{cases}
Q_{k,2t},&2t<b,\\
A_{k+1}+(2t-b)Y,&2t\ge b.
\end{cases} \qquad\text{(10)}
```

For $1\le u\le b-2$, let $`Z_{k,u}=A_{k+1}+uY`$. Its canonical
word is

```math
\boxed{
Z_{k,u}=[1,u+1,u-1](b-1)^{k-1}
[b-u-1,\ b-u-2,\ b-u-2,\ b-u]
0^{k-1}[u,u].} \qquad\text{(11)}
```

The central block has value

```math
N=b^4-C\bigl(b+u(b^2+1)\bigr).
```

To normalize it, write
$N=b^4-ub^3-(u+1)b^2-(u+1)b-u$, then borrow from
right to left. The last digit becomes $b-u$, the next two become
$b-u-2$, and the first becomes $b-u-1$. All are valid for
$1\le u\le b-2$. Its reversal has value $N+b^3-1$, because the
last and first digits differ by one and the middle two are equal.
The same concatenation calculation as in (8) gives

```math
R_b(Z_{k,u})=uCb^5q^2+
 Cb^2\bigl(b^3-b-u(b^2+1)\bigr)q
 +C\bigl(ub-(b^2-1)\bigr), \qquad\text{(12)}
```

```math
\begin{aligned}
T_b(Z_{k,u})={}&Cb^4(b+uC)q^2\\
&+C\bigl(b^5-b^3-b^2-ubC(b^2+1)\bigr)q\\
&+C^2\bigl(u-(b-1)\bigr).
\end{aligned}
\qquad\text{(13)}
```

These formulas describe what happens if a nonpower base reaches a D phase;
they do not assert that its original A trajectory reaches D.

## 5. What is obstructed, and what remains possible

Let $m=\lceil\log_2 b\rceil$. Starting at $A_k$, the successive
parameters are $1,2,4,\ldots,2^{m-1}$. The first boundary successor is

```math
T_b^{m+1}(A_k)=
\begin{cases}
D_k,&b=2^m,\\
W_{k,\,2^m-b},&b<2^m.
\end{cases} \qquad\text{(14)}
```

Thus the original doubling-and-reset mechanism closes exactly when the base
is a power of two. For every other base, $u=2^m-b$ lies in
$`\{1,\ldots,b-2\}`$.

Every W and Z word is nonpalindromic. If $u\ne1$, its first and last
digits differ. If $u=1$, its second digit is two and its penultimate digit
is one. Moreover, neither word belongs to any original A, D, P, H, or Q
phase, regardless of the run parameter:

- A and D end in zero, whereas W and Z end in $`u>0`$.
- P, H, and Q have equal first two digits, whereas W and Z begin with
  $`[1,u+1]`$.

This is an exact obstruction to closure within that specific template
collection. It is not an obstruction to adding new templates, returning to
the old collection after more steps, constructing a different family, or
proving a Lychrel number in one of these bases.

### Explicit wider-core continuation in bases 6, 10, and 12

Substitution into (9) gives the following identities for every $k\ge2$.
The entries in the last column are digit words in the indicated base; in
base 12, `A` and `B` denote digits ten and eleven.

| Base | $u$ | $f$ | $`T_b(W_{k,u})`$, as a polynomial in $q=b^k$ | Canonical word |
| --- | --- | --- | --- | --- |
| 6 | 2 | 0 | $30240q^2+3402q-147$ | $`352\,0^{k-2}\,2342\,5^{k-2}\,153`$ |
| 10 | 6 | 1 | $836000q^2+28930q-363$ | $`836\,0^{k-2}\,2892\,9^{k-2}\,637`$ |
| 12 | 4 | 0 | $1437696q^2+141492q-1183$ | $`594\,0^{k-2}\,69A6\,B^{k-2}\,395`$ |

Here the polynomial coefficients are ordinary decimal integers. For a direct
derivation of the words, a prefix of value $L$ and width three, a middle
block of value $M$ and width four, and a suffix of value $V$ and width
three satisfy

```math
\mathrm{value}\bigl(L\,0^{k-2}\,M\,(b-1)^{k-2}\,V\bigr)
=Lb^3q^2+(M+1)bq+V-b^3. \qquad\text{(15)}
```

Their values in the three rows are, respectively,

```math
(L,M,V)=(140,566,69),\quad(836,2892,637),\quad(832,11790,545).
```

Substitution in (15) reproduces every coefficient in the table. All three
words are nonpalindromic: the decimal word has unequal endpoints; the base-6
and base-12 words have unequal third and third-from-last digits. Empty runs
at $k=2$ cause no issue.

This is a useful new state description: overshooting the boundary does not
immediately destroy the two growing runs. The fixed middle grows from three
digits to four, the ends grow, and the free runs have length $k-2$.
A proposed infinite proof must control subsequent growth of these fixed
parts. Deriving longer prefixes while also increasing the required minimum
$k$ would not prove that any one fixed seed avoids palindromes forever.

## 6. Finite counterexamples to a naive all-base extension

The following full trajectories use the same $A_k$ seed as the proved
power-of-two family. Each reaches its first palindrome at the stated last
row. All entries are written in their column's base.

| Step | Base 6, $k=3$ | Base 10, $k=2$ | Base 12, $k=2$ |
| --- | --- | --- | --- |
| 0 | `10555450000` | `109989000` | `10BBAB000` |
| 1 | `11005345501` | `110978901` | `110B9AB01` |
| 2 | `22004135512` | `220857912` | `220A79B12` |
| 3 | `44001315534` | `440615934` | `440837B34` |
| 4 | `131553030022` | `880131978` | `880373B78` |
| 5 | `352023425153` | `1759263066` | `153B727044` |
| 6 | `1143552145450` | `8362892637` | `59469A6395` |
| 7 | `2133405143301` | `15725875275` | `B68188086A` |
| 8 | `3211224231013` | `72983728026` | `1A142542519` |
| 9 | `10312552452140` | `135066466953` | **`AB666A666BA`** |
| 10 | `14442422413441` | `494731127484` | |
| 11 | `33314245242322` | `979452264978` | |
| 12 | `100042543524055` | `1858914519957` | |
| 13 | `1050512333204100` | `9458068718538` | |
| 14 | `1104540105355001` | `17816247327087` | |
| 15 | `2114515120253012` | `95888621588958` | |
| 16 | `4222435335451124` | `181877134277817` | |
| 17 | `12434425115233352` | `900649566055998` | |
| 18 | `42212120312121213` | `1800200232002007` | |
| 19 | `113424242014242441` | **`8802202552022088`** | |
| 20 | `302111052301111152` | | |
| 21 | **`553222155551222355`** | | |

These three terminating trajectories refute an extension saying that every
$A_k$ is Lychrel in every even base. They say nothing decisive about the
other $k$ values in the same base.

An exploratory run on 2026-10-19 checked $2\le k\le8$ through 300
additions, stopping at the first palindrome. The first-hit step lists were:

| Base | First palindrome steps for $k=2,3,4,5,6,7,8$ |
| --- | --- |
| 3 | `6, 6, —, —, —, —, —` |
| 5 | `—, —, —, —, —, —, —` |
| 6 | `—, 21, —, —, —, —, —` |
| 7 | `9, —, —, —, —, —, —` |
| 10 | `19, —, —, —, —, —, —` |
| 12 | `9, —, —, —, —, —, —` |
| 14 | `—, —, —, —, —, —, —` |
| 18 | `—, 18, —, —, —, —, —` |

A dash means only that no palindrome was found at steps zero through 300.
It is not an infinite-step assertion.

## 7. Reproducible arithmetic checks

The following command checks (1)--(13), their digit bounds and their stated
nonpalindromicity for every base 2 through 64, every admissible $t,u$, and
$`k\in\{2,3,5\}`$. It exercises 23,814 parameter cases: 6,048 P cases,
6,048 Q cases, 5,859 W cases, and 5,859 Z cases. The source of
`lychrelf.core` was inspected before use; its addition proceeds digit by
digit with explicit carries. The independent `rev` function below evaluates
the reversed digits by place values.

These finite checks corroborate the formulas; the preceding algebra is what
establishes them for all allowed parameters.

```bash
python3 - <<'PY'
from lychrelf.core import digits_from_int, int_from_digits, reverse_add

def value(word, b):
    assert word[0] and all(0 <= digit < b for digit in word)
    return int_from_digits(tuple(word[::-1]), b)

def rev(n, b):
    result = 0
    for digit in digits_from_int(n, b):
        result = result * b + digit
    return result

counts = dict(P=0, Q=0, W=0, Z=0)
for b in range(2, 65):
    for k in (2, 3, 5):
        q, C = b**k, b+1
        X = C*(b**3*q*q-b*C*q+1)
        E, J = C*(b**3*q-b), b*(b*b-1)*q
        Y = C*(b**4*q*q-b*(b*b+1)*q+1)
        F = C*(b**4*q-b)
        D, Ap = C*(b**4*q*q-b*q), C*(b**5*q*q-b*b*q)
        for t in range(1, b):
            e = 2*t//b
            P = ([t,t]+[0]*(k-1)
                 +[b-t-e,b-1-2*t+b*e,b-1-t]
                 +[b-1]*(k-1)+[t-1,t])
            p = value(P, b)
            assert p == t*X+E and rev(p,b) == t*X+e*J
            target = 2*t*X+E if not e else D+(2*t-b)*X
            assert int_from_digits(reverse_add(P[::-1],b).result,b) == target
            assert P != P[::-1]
            counts['P'] += 1
            Q = ([t,t]+[0]*(k-1)+[b-t]+[b-1-t]*3
                 +[b-1]*(k-1)+[t-1,t])
            z = value(Q,b)
            assert z == t*Y+F and rev(z,b) == t*Y
            assert int_from_digits(reverse_add(Q[::-1],b).result,b) == 2*t*Y+F
            assert Q != Q[::-1]
            counts['Q'] += 1
        for u in range(1,b-1):
            f = (2*u+1)//b
            W = ([1,u+1,u-1]+[b-1]*(k-1)
                 +[b-1-u-f,b-2-2*u+b*f,b-1-u]
                 +[0]*(k-1)+[u,u])
            w = value(W,b)
            assert w == D+u*X
            rw = (u*C*b**4*q*q
                  +((b+f)*(b*b-1)-u*C*C)*b*b*q
                  +C*(u*b-(b*b-1)))
            assert rev(w,b) == rw
            tw = (C*b**3*(b+u*C)*q*q
                  +(-C*b-u*C**3*b+b*b*(b+f)*(b*b-1))*q
                  +C*C*(u-(b-1)))
            assert w+rw == tw and W != W[::-1]
            counts['W'] += 1
            Z = ([1,u+1,u-1]+[b-1]*(k-1)
                 +[b-u-1,b-u-2,b-u-2,b-u]+[0]*(k-1)+[u,u])
            z = value(Z,b)
            assert z == Ap+u*Y
            rz = (u*C*b**5*q*q+C*b*b*(b**3-b-u*(b*b+1))*q
                  +C*(u*b-(b*b-1)))
            assert rev(z,b) == rz
            tz = (C*b**4*(b+u*C)*q*q
                  +C*(b**5-b**3-b*b-u*b*C*(b*b+1))*q
                  +C*C*(u-(b-1)))
            assert z+rz == tz and Z != Z[::-1]
            counts['Z'] += 1
print(counts, 'total:', sum(counts.values()))
PY
```

The finite trajectory table and exploratory first-hit table can be regenerated
with the following command. Set `bases` to `(6, 10, 12)` and `lengths` to
`(2, 3)` and uncomment the marked line to print the complete paths.

```bash
python3 - <<'PY'
from lychrelf.core import digits_from_int, int_from_digits, reverse_add, format_digits

bases = (3, 5, 6, 7, 10, 12, 14, 18)
lengths = range(2, 9)
for b in bases:
    results = []
    for k in lengths:
        n = (b+1)*(b**(2*k+3)-b**(k+1))
        hit = None
        for step in range(301):
            digits = digits_from_int(n,b)
            # print(b, k, step, format_digits(digits,b))
            if digits == digits[::-1]:
                hit = step
                break
            if step < 300:
                n = int_from_digits(reverse_add(digits,b).result,b)
        results.append(hit)
    print(b, results)
PY
```

## 8. Next proof obligation

The explicit W and Z states, and the three wider-core successor words, give
starting points for a larger symbolic transition system. A useful next result
would identify a finite collection of such cores, with proved run-length
updates, that closes while keeping all runs valid and all words
nonpalindromic. If the core set keeps growing, another invariant is needed.
Neither a long finite path nor an indefinitely extendable path with a
different seed for each length is sufficient.

## 9. An arbitrary-core two-step identity

The preceding analysis fixes the central core to $`[b-2,b-1]`$.
There is also an exact two-step identity for an arbitrary finite core,
which identifies another reason that binary deserves separate treatment.

### Domains and the first-step normalization

Fix $b\ge2$, $k\ge2$, and a width $\ell\ge1$. Put
$B=b^\ell$, $q=b^k$, and $C=b+1$. Let W be any word of
exactly $\ell$ digits ending in $b-1$. Leading zeros **inside W**
are allowed. Write $w$ for its value, and $r$ for the value of its
reversal at the same fixed width. Thus

```math
0\le w<B,\qquad w\equiv b-1\pmod b,\qquad
\frac{(b-1)B}{b}\le r\le B-1.
```

Define

```math
\mathcal A_{k,W}=10(b-1)^kW0^{k+1},\qquad
c=w-B+b(r+1).
```

The elementary digit bounds give

```math
(b-2)B+2b-1\le c\le bB-1. \qquad\text{(16)}
```

For the lower bound, use $w\ge b-1$ and
$r\ge(b-1)B/b$; for the upper bound use $w,r\le B-1$.
In particular, $`1\le c<bB`$, so $bc-1$ has a valid representation
of width $\ell+2$ after padding with leading zeros if needed.

Appending the core to the prefix, then appending the zeros, gives

```math
\mathcal A_{k,W}=((Cq-1)B+w)bq
                =bBCq^2+b(w-B)q. \qquad\text{(17)}
```

In reverse order, the final zeros disappear numerically. The remaining word
is the reversal of W, then $(b-1)^k$, then `01`. Therefore

```math
R_b(\mathcal A_{k,W})=(rq+q-1)b^2+1
                     =b^2(r+1)q-(b^2-1).
```

Adding these equations proves

```math
\boxed{T_b(\mathcal A_{k,W})=bBCq^2+bcq-(b^2-1).} \qquad\text{(18)}
```

Let V be the fixed-width word of length $\ell+2$ whose value is
$bc-1$. The canonical full word in (18) is

```math
\mathcal H_{k,W}=11\,0^{k-1}\,V\,(b-1)^{k-2}\,01. \qquad\text{(19)}
```

Indeed, concatenating the blocks gives

```math
\left[
 \left(C\frac qb\,b^2B+(bc-1)\right)\frac q{b^2}
 +\left(\frac q{b^2}-1\right)
\right]b^2+1
=bBCq^2+bcq-(b^2-1).
```

All runs have nonnegative lengths, including the empty maximum-digit run
when $k=2$. The full word starts with `11`, regardless of leading
zeros in V, and hence is canonical. It is nonpalindromic because its second
digit is one and its penultimate digit is zero.

### Reverse the normalized first step

Let

```math
v=\mathrm{rev}_{\ell+2}(bc-1),
```

where the subscript requires reversal of **all** $\ell+2$ digits,
including leading zeros. Reversing (19) gives the word

```math
10\,(b-1)^{k-2}\,\mathrm{rev}(V)\,0^{k-1}\,11.
```

The initial `10` followed by the maximum-digit run has value
$b(q/b^2)+(q/b^2-1)=Cq/b^2-1$. The full reversal is therefore

```math
\begin{aligned}
R_b(\mathcal H_{k,W})
&=\left[\left(C\frac q{b^2}-1\right)b^2B+v\right]
   \frac qb\,b^2+C\\
&=bBCq^2+b(v-b^2B)q+C.
\end{aligned} \qquad\text{(20)}
```

Combining (18) and (20) proves the arbitrary-core identity

```math
\boxed{
T_b^2(\mathcal A_{k,W})
=2bBCq^2+b(c+v-b^2B)q-(b-2)(b+1).
} \qquad\text{(21)}
```

No assumption about later steps or closure is used in this calculation.

### Exact obstruction to the same two-step shell

For $b\ge3$, the last digit in (21) is

```math
T_b^2(\mathcal A_{k,W})\equiv2\pmod b. \qquad\text{(22)}
```

The number therefore cannot be any word of the form
$10(b-1)^{k'}W'0^{k'+1}$ with $k'\ge0$: every such word ends
in zero. This observation already rules out a return to that shell at
exactly two steps, for each individual seed in the stated domain.

If a proposed identity keeps the same $k$ and uses a fixed new core
width $\ell'$ for all $k\ge2$, coefficient comparison gives another
necessary condition. Equation (17) applied to the new core has leading
coefficient $b^{\ell'+1}C$, so (21) would require

```math
b^{\ell'}=2B=2b^\ell. \qquad\text{(23)}
```

An integral power of the integer base equals two only for $b=2$, in
which case $\ell'=\ell+1$. In the same binary case the constant term
in (21) vanishes. Thus both these necessary algebraic conditions select
binary.

This does **not** establish closure for every binary core. Formally solving
for a new binary core value gives

```math
w'=c+v-2B,
```

but $w'$ must still fit in its proposed width $\ell+1$, and any
additional core restrictions must also be verified. For example,
$b=2,\ell=2,W=11$ gives $B=4,c=7,v=11$, hence $w'=10$,
which does not fit in three binary digits. At $k=2$, the actual pair
of additions gives

```math
101111000_2\ \xrightarrow{\;T_2^2\;}\ 1100010000_2,
```

whose leading digits already differ from the required `10` shell.

The obstruction for $b\ge3$ applies to this exact two-step return.
It does not exclude longer recurrences, a different shell, a sequence of
different cores, or other nonpalindromic invariant sets.

### Exhaustive finite cross-check of the arbitrary-core formulas

The following command enumerates every width-$`\ell`$ core ending in
$b-1$ for $2\le b\le12$, $1\le\ell\le4$, and
$`k\in\{2,3,5\}`$, including cores with leading zeros. All **20,460**
parameter cases passed. It checks the canonical first word, both integer
identities, the bounds on $c$, and the last-digit obstruction.

```bash
python3 - <<'PY'
from lychrelf.core import int_from_digits, reverse_add

def digits_fixed(n, b, width):
    digits = []
    for _ in range(width):
        n, digit = divmod(n,b)
        digits.append(digit)
    assert n == 0
    return digits[::-1]

def rev_width(n, b, width):
    result = 0
    for digit in digits_fixed(n,b,width)[::-1]:
        result = result*b+digit
    return result

count = 0
for b in range(2,13):
    for ell in range(1,5):
        B = b**ell
        for w in range(b-1,B,b):
            r = rev_width(w,b,ell)
            c = w-B+b*(r+1)
            assert (b-2)*B+2*b-1 <= c <= b*B-1
            V = b*c-1
            v = rev_width(V,b,ell+2)
            for k in (2,3,5):
                q = b**k
                A = [1,0]+[b-1]*k+digits_fixed(w,b,ell)+[0]*(k+1)
                a = int_from_digits(A[::-1],b)
                assert a == b*B*(b+1)*q*q+b*(w-B)*q
                first = reverse_add(A[::-1],b).result
                H = ([1,1]+[0]*(k-1)+digits_fixed(V,b,ell+2)
                     +[b-1]*(k-2)+[0,1])
                assert first == tuple(H[::-1])
                assert int_from_digits(first,b) == b*B*(b+1)*q*q+b*c*q-(b*b-1)
                second = reverse_add(first,b).result
                assert int_from_digits(second,b) == (
                    2*b*B*(b+1)*q*q+b*(c+v-b*b*B)*q-(b-2)*(b+1))
                assert second[0] == (2 if b >= 3 else 0)
                count += 1
print('Checked arbitrary-core parameter cases:', count)
PY
```
