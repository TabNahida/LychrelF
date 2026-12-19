# Exact boundary dynamics for one growing constant-digit run

This note replaces sampled run fitting for the one-run class by a direct
map on two rational coefficients. It derives canonical finite boundaries,
reversal, an autonomous boundary transition, and a sufficient recurrence
certificate. It also proves an obstruction that includes extreme digits:

> If $b-1$ is a power of two, there is no growing boundary cycle with one
> growing **constant-digit** run, even after a finite symbolic preperiod.

The obstruction includes bases 2, 3, 5, 9, 17, and 33. It does not exclude
Lychrel numbers in those bases, cycles with two growing runs, repeating
blocks of length greater than one, or trajectories with unbounded fixed
boundaries. The known base-four Seal family is a positive control: the
map recovers its six-step cycle and growth of three digits exactly. No
new Lychrel example or claim of mathematical novelty is made here.

The implementation is
[`one_run_boundaries.py`](../lychrelf/one_run_boundaries.py); the exact
control, transfer obstructions, and base table are preserved in
[`one_run_boundary_analysis.json`](../results/one_run_boundary_analysis.json).
This follows the bulk filter in
[equal-interior search](equal-interior-search.md), but is a structural
derivation rather than an extension of that bounded candidate enumeration.

## 1. The coefficient class and the fixed parameter

Fix $b\ge2$ and write $n=b-1$. Throughout one trajectory use

$$
q=b^k,\qquad N_k=Aq+C,\qquad A>0.                         \tag{1}
$$

The same original $q$ is retained at every phase. The admissible class is

$$
nA\in\mathbb Z[1/b],\qquad nC\in\mathbb Z,
\qquad A b^k+C\in\mathbb Z\text{ for all sufficiently large }k. \tag{2}
$$

Here $\mathbb Z[1/b]$ allows denominators dividing a power of $b$, including
partial factors when $b$ is composite. For example, $1/8\in\mathbb Z[1/6]$.
All numbers are exact rationals; floating-point coefficients are rejected.

Every word $U d^k Z$ belongs to this class. If $H$ is the value of $U$,
$t$ is the width of $Z$, $Z_0$ is its value, and $\alpha=d/n$, then

$$
\operatorname{value}_b(Ud^kZ)
 =(H+\alpha)b^t q+(Z_0-\alpha b^t).                       \tag{3}
$$

Conversely, every eventually integral rational expression (1) belongs
to (2). Indeed,

$$
N_{k+1}-N_k=A(b-1)b^k
$$

is integral for all sufficiently large $k$, establishing the first
condition. After choosing a sufficiently large $k$, $nA b^k$ is an integer;
therefore $nC=nN_k-nA b^k$ is an integer. The next section constructs an
eventual one-run representation for every such pair. Thus the coefficient
class is complete for eventually integral rational linear functions of
$b^k$, not merely a selection of small finite words.

## 2. Deriving canonical boundaries without samples

### 2.1 Normalize the leading coefficient

There is a unique integer $r$, possibly negative, such that

$$
T=nA b^r\in\mathbb Z_{>0},\qquad b\nmid T.                \tag{4}
$$

Existence follows by first multiplying by enough powers of $b$ to clear
the denominator and then removing every remaining factor of $b$.
Uniqueness follows because multiplying such a $T$ by a positive power of
$b$ makes it divisible by $b$, while dividing it by $b$ is not integral.

Initially write

$$
T=nH+d,\qquad 0\le d\le b-2,\qquad \alpha=d/n,
\qquad A b^r=H+\alpha.                                    \tag{5}
$$

There is one necessary alternate representation. If $d=0$ and $C<0$,
replace $H$ by $H-1$ and set $d=b-1$, $\alpha=1$. This gives the
maximum-digit expansion appropriate to a negative constant. Since
$H+\alpha>0$ is then a positive integer, the adjusted $H$ is nonnegative.

The eventual integrality condition is exactly

$$
\alpha+C\in\mathbb Z.                                    \tag{6}
$$

For sufficiently large $k$, $k-r\ge0$ and $b^{k-r}\equiv1\pmod n$.
Consequently $(H+\alpha)b^{k-r}+C$ is integral precisely when (6) holds.
This is checked explicitly; admissible denominator shapes alone do not
imply integrality.

### 2.2 Find the shortest fixed suffix

Choose the least integer $t\ge0$ such that

$$
Z=\alpha b^t+C\in\mathbb Z,\qquad 0\le Z<b^t.             \tag{7}
$$

Integrality holds for every $t\ge0$ by (6). Existence of the inequalities
has three cases:

* If $0<\alpha<1$, the term $\alpha b^t$ eventually lies farther than
  $|C|$ from either endpoint.
* If $\alpha=0$, the convention above ensures $C\ge0$, and eventually
  $b^t>C$.
* If $\alpha=1$, the convention ensures $C<0$, and eventually
  $b^t\ge-C$; the strict upper inequality already holds.

Let $U$ be the canonical base-$b$ digits of $H$, with the empty word for
$H=0$, and put $h=|U|$. Let the suffix word $Z$ contain exactly $t$ digits,
retaining its leading zeros. The context distinguishes its word and value.
Then

$$
\boxed{N_k=\operatorname{value}_b
 \left(U\,d^{\,k-r-t}\,Z\right),\qquad
 k\ge K_0=\max(0,r+t+1).}                                 \tag{8}
$$

To verify (8), expand the run as a geometric sum:

$$
\begin{aligned}
\operatorname{value}_b(Ud^{k-r-t}Z)
 &=H b^{k-r}+\alpha(b^{k-r-t}-1)b^t+Z\\
 &=(H+\alpha)b^{k-r}+(Z-\alpha b^t)\\
 &=A b^k+C.
\end{aligned}                                             \tag{9}
$$

The domain gives at least one growing-run digit. If $U$ is empty, then
$d>0$, so the representation still has a nonzero leading digit.

These boundaries are canonical, rather than arbitrarily padded. If the
last digit of nonempty $U$ were $d$, then $nH+d$ would be divisible by $b$,
contradicting (4). If the first digit of a nonempty suffix were $d$, removing
it would replace (7) by the same condition at $t-1$, contradicting
minimality. Both arguments also apply to $d=0$ and $d=b-1$.

The total digit length on this domain is

$$
L_k=h+(k-r-t)+t=k-r+h.                                    \tag{10}
$$

The integer $r$ describes the boundary decomposition. It is not a change
of parameter origin: the stored coefficient remains $A$ in the original
$q=b^k$.

## 3. Same-origin reversal and closure of the class

Write $\bar H$ for the value of the reversal of $U$ and $\bar Z$ for
the value of the reversal of the full width-$t$ suffix. Their leading
zeros may disappear numerically, but their source widths remain $h,t$.
Reversing (8), with $\ell=k-r-t$, gives

$$
\begin{aligned}
R_b(N_k)
 &=\bar Z b^{\ell+h}+\alpha(b^\ell-1)b^h+\bar H\\
 &=b^{h-r-t}(\bar Z+\alpha)q+(\bar H-\alpha b^h).
\end{aligned}                                             \tag{11}
$$

Thus the exact coefficient map is

$$
\boxed{A_R=b^{h-r-t}(\bar Z+\alpha),\qquad
 C_R=\bar H-\alpha b^h,\qquad
 (A,C)\longmapsto(A+A_R,C+C_R).}                            \tag{12}
$$

Negative exponents in (12) are rational powers, never floating-point
approximations. The formula permits $A_R=0$, as in $R_b(b^k)=1$.
The successor still has positive leading coefficient.

Its denominator conditions follow directly from (12), and eventual
integrality follows from actual integer reversal and addition on (8).
Therefore reverse-and-add preserves the admissible class. There is no need
to guess the next run shape or interpolate coefficients from three values.
For any finite number of transitions, taking the maximum of their domain
bounds gives one common domain on which every displayed edge is exact.

That statement is finite. If the domain bounds grow without limit, it
does not provide any fixed integer whose infinite trajectory is covered.

## 4. An autonomous boundary map and a cycle certificate

The finite boundary state can be represented by $(H,d,Z,t)$. It determines
$h,\alpha$ and $C=Z-\alpha b^t$. The scale coordinate is $r$. Put
$B=H+\alpha=A b^r$. Multiplying the new leading coefficient in (12) by
$b^r$ gives the local formula

$$
\begin{aligned}
Q&=B+b^{h-t}(\bar Z+\alpha),\\
C'&=C+\bar H-\alpha b^h.                                  \tag{13}
\end{aligned}
$$

Normalize $(Q,C')$ by Section 2, obtaining a new boundary and normalization
exponent $\rho$. For the original coefficients, the new scale is

$$
r'=r+\rho.                                               \tag{14}
$$

Equations (13)–(14) show that the boundary transition is independent of
$r$. The boundaries evolve autonomously, and $r$ accumulates the change
in scale. This is a finite-dimensional arithmetic map, **not** a proven
finite-state system: $H,Z,h,t$ can grow without bound.

Suppose the same boundary state occurs at steps $j$ and $j+p$, and

$$
r_{j+p}=r_j-g,\qquad g\ge1.                               \tag{15}
$$

Then $C_{j+p}=C_j$, $A_{j+p}=b^g A_j$, and

$$
T_b^p(N_{j,k})=N_{j,k+g},\qquad T_b(x)=x+R_b(x).           \tag{16}
$$

Once every phase is nonpalindromic on a common domain $k\ge K$, (16)
can be iterated indefinitely: $k+g$ stays in that domain. A verified finite
preperiod from the starting family to phase $j$ is covered in the same way.
At the terminal return, the boundary domain is no stronger than its
earlier copy, because $r$ decreased by $g$.

Equation (10) also gives a useful check. Each actual addition increases
length by zero or one. Summing those increments over a closed boundary
cycle gives

$$
g=\#\{\text{overflowing steps in the cycle}\},\qquad p\ge g. \tag{17}
$$

### Universal nonpalindromicity

At a phase the exact difference is

$$
N_k-R_b(N_k)=(A-A_R)b^k+(C-C_R).                           \tag{18}
$$

If both coefficients vanish, that whole phase is palindromic and no
nonpalindromic family certificate is issued. A nonzero constant difference
never vanishes. Otherwise the only possible root is the rational number

$$
q_*=-\frac{C-C_R}{A-A_R}.                                 \tag{19}
$$

If $q_*$ is not a nonnegative integer power of $b$, the phase is safe for
all allowed $k$. If $q_*=b^e$ for an integer $e\ge0$, the tail $k\ge e+1$
is safe. The maximum of these bounds and the boundary bounds is recorded
once for the whole finite certificate.

For example, in base three, $54\cdot3^k-11$ has the word
$1\,2^k\,121$. At $k=1$ it is the palindrome $12121_3$; for larger $k$
that phase is nonpalindromic. Formula (18) is $3\cdot3^k-9$, so the exact
exclusion is $k\ge2$. This example illustrates domain handling only and
is not a growing cycle certificate.

## 5. Extreme digits cannot close, and a whole-base obstruction

The bulk residue obeys the doubling law

$$
d'\equiv2d\pmod n.                                       \tag{20}
$$

Here is an algebraic derivation that does not assume the next boundary
width. Choose $s$ large enough that $s\ge0$ and $s+h-t\ge0$. From (13),

$$
nQb^s=(nH+d)b^s+(n\bar Z+d)b^{s+h-t}\equiv2d\pmod n.
$$

Normalizing the leading coefficient removes powers of $b$ from this
integer. Because $b\equiv1\pmod n$, this does not change its residue.
The normalized digit is consequently $2d\pmod n$, with zero residue
represented by either 0 or $n$ according to the sign convention for $C'$.

### 5.1 The zero bulk is absorbing with strictly increasing C

If $d=0$, then $\alpha=0$ and $C\ge0$. Since the input has a nonzero
leading digit, $H>0$, so $\bar H>0$. Formula (12) gives

$$
C'=C+\bar H>C\ge0.                                      \tag{21}
$$

By (20) the next bulk has zero residue, and its positive constant selects
$d'=0$. Thus zero is absorbing and $C$ strictly increases at every step.
An identical boundary return would require the identical value of $C$,
which is impossible.

### 5.2 The maximum bulk is absorbing with strictly decreasing C

If $d=n$, then $\alpha=1$ and $C<0$. For a width-$h$ prefix,
$0\le\bar H\le b^h-1$, including $h=0,\bar H=0$. Therefore

$$
C'=C+\bar H-b^h<C<0.                                    \tag{22}
$$

The next zero residue is represented by $d'=n$. This bulk is also absorbing,
and its strictly decreasing $C$ again forbids any boundary return.

The increments in (21) and (22) are nonzero integers. Hence after entering
either extreme, $|C|$ grows at least linearly with the number of transitions.
For zero bulk, $C=Z<b^t$; for maximum bulk, $-C=b^t-Z\le b^t$.
Consequently the canonical suffix width $t$ must become unbounded. This
gives a concrete reason why these trajectories cannot stay in a finite
set of boundary states.

For the extreme digits, this is also the degree-one specialization of the
more general [polynomial constant-drift argument](polynomial-drift-review.md).
The rational coefficient class here additionally admits the nonextreme
bulk digits needed for the base-four control and for the doubling analysis.

### 5.3 Necessary bulk periods for every one-run boundary cycle

Any closed boundary cycle must therefore stay in $1\le d\le b-2$.
If it has period $p$, (20) requires

$$
(2^p-1)d\equiv0\pmod n.
$$

Writing $M=n/\gcd(d,n)$, this is equivalent to $M\mid2^p-1$. Thus

$$
\boxed{M\text{ is odd},\qquad
       \operatorname{ord}_M(2)\mid p.}                    \tag{23}
$$

The condition is sufficient for recurrence of the bulk digit alone. It
does not make the finite boundaries close. If $n=2^a u$ with $u$ odd,
exactly $u-1$ digits satisfy it: the nonzero multiples of $2^a$ below $n$.

A transient digit has reduced modulus $M=2^e v$, with $v$ odd. After
exactly $e$ doublings it reaches a nonzero cycle of period
$\operatorname{ord}_v(2)$ if $v>1$, or zero residue if $v=1$. A digit that
cannot itself lie on a cycle can therefore precede a cycle in some bases.
The implementation distinguishes this from excluding an eventual cycle.

### 5.4 The case b-1 is a power of two

If $b-1=2^a$, every nonextreme digit reaches zero residue after finitely
many doublings. It then enters an absorbing extreme, whose constant is
strictly monotone. Therefore neither a direct cycle nor an eventual cycle
after a finite preperiod is possible. This proves the stated obstruction.
The case $a=0$, base two, is included: both available digits are already
extreme.

| Base | Digits that can lie on a one-run boundary cycle | Minimum bulk periods |
| --- | --- | --- |
| 2, 3, 5, 9, 17, 33 | None | All such boundary cycles excluded |
| 4 | 1, 2 | 2 |
| 6 | 1, 2, 3, 4 | 4 |
| 7 | 2, 4 | 2 |
| 8 | 1 through 6 | 3 |
| 10 | 3, 6; the other digits 1 through 8 | 2; 6 |
| 13 | 4, 8 | 2 |

This strengthens the earlier exclusion of cycles consisting solely of
nonextreme digits by proving that extreme digits cannot supply an escape
route. It remains an obstruction for this particular mechanism. For
example, the repository's proved binary constructions use two growing
runs and are outside the hypothesis.

## 6. Exact six-state control in base four

The known family comes from [David Seal's MathPages note](https://www.mathpages.com/home/dseal.htm).
Its initial word, with a unit run-length parameter, is

```text
103320200023 2^(2+k) 302333113230
```

For this word $H=5212171$, $d=2$, $t=12$, $Z=13366764$, and $r=-14$.
Equations (5) and (7) give

$$
A=(5212171+2/3)4^{14}=4197395034275840/3,
\qquad C=13366764-(2/3)4^{12}=6545860/3.
$$

The fixed-width reversals are $\bar H=14689009$ and $\bar Z=3891171$.
Substitution in (12) yields

$$
A_R=4^{14}(3891171+2/3)=3133585322147840/3,
\qquad C_R=14689009-(2/3)4^{12}=10512595/3.
$$

Adding gives the next pair; repeating the same algebra gives this complete
boundary table. Leading zeros in the suffix are significant.

| Phase | r | U | d | t | Z, padded to width t | Run length | Total length | Overflow to next phase |
| --- | ---: | --- | ---: | ---: | --- | --- | --- | --- |
| 0 | -14 | 103320200023 | 2 | 12 | 302333113230 | k+2 | k+26 | No |
| 1 | -14 | 202232133233 | 1 | 12 | 223001203131 | k+2 | k+26 | Yes |
| 2 | -14 | 1000200300221 | 2 | 13 | 3221333101333 | k+1 | k+27 | Yes |
| 3 | -17 | 10331220232 | 1 | 11 | 02023122000 | k+6 | k+28 | No |
| 4 | -18 | 1102001231 | 2 | 11 | 31232001301 | k+7 | k+28 | No |
| 5 | -17 | 21330102132 | 1 | 10 | 3213003312 | k+7 | k+28 | Yes |
| 6 | -17 | 103320200023 | 2 | 12 | 302333113230 | k+5 | k+29 | Return |

All six boundary domains include $k=0$. For completeness, the coefficients
below are multiplied by three to display integers. Each row's $A+A_R,C+C_R$
is the next row's $A,C$.

| Phase | 3A | 3C | 3A_R | 3C_R |
| --- | ---: | ---: | ---: | ---: |
| 0 | 4197395034275840 | 6545860 | 3133585322147840 | 10512595 |
| 1 | 7330980356423680 | 17058455 | 6287879097548800 | 32740070 |
| 2 | 13618859453972480 | 49798525 | 53436145656135680 | -52279805 |
| 3 | 67055005110108160 | -2481280 | 2210447868559360 | 4881875 |
| 4 | 69265452978667520 | 2400595 | 65059047908311040 | -609905 |
| 5 | 134324500886978560 | 1790690 | 134308781306675200 | 4755170 |

After six steps, $A_6=4^3 A_0$, $C_6=C_0$. All six nonpalindrome
differences have nonzero slope. Their possible rational roots are between
zero and one, except the phase-four root, which is negative; none is
$4^k$ for $k\ge0$. Thus the common certified domain is exactly the stated
sufficient domain $k\ge0$, and

$$
T_4^6(N_{0,k})=N_{0,k+3}
$$

holds with all six phases nonpalindromic for every integer $k\ge0$.
There are exactly three overflows, agreeing with (17). The bulk alternates
2 and 1, with period two; the full boundary needs three bulk periods to
return.

The stored older certificate uses $q_{\rm old}=4^m$ and a cubic monomial
$q_{\rm old}^3$. Replacing that monomial by the new $q=4^k$ corresponds to
$k=3m$ and gives the same coefficients. The script compares all eighteen
input/reversal/successor polynomial pairs to that independent stored
certificate. It also uses direct digit arithmetic at $k=0,1,2,7,19$.
Those finite checks are regressions; the proof is equations (8)–(19) and
the exact return.

## 7. Why two natural digitwise transfers fail

Bulk periods alone do not transfer the known base-four boundaries. Two
literal transfer proposals have short obstructions.

First consider the digit map

$$
0\mapsto0,\quad1\mapsto1,\quad2\mapsto b-2,\quad3\mapsto b-1,
\qquad b\ge3.
$$

The transferred initial phase starts with 1 and ends with 0. Its next
leading digit is therefore $1+c$, where the incoming carry $c$ is 0 or 1.
There is no overflow since $1+c<b$. The prescribed next phase starts with
$b-2$. For every $b\ge5$, that digit is at least 3, so the first transition
already contradicts the proposed phasewise transfer.

Base three remains after this endpoint argument. At $k=0$, the transferred
input has decimal value 1109986134918. Its actual reverse-and-add successor
is 1849110440416, while the transferred prescribed next phase is
999499434298. The difference is 849611006118, not zero. The exact input and
target digit arrays are saved in the result artifact. Base four itself
passes the full exact control.

Second, for $b=3s+1$, transfer a base-four digit $j$ to $sj$. The repeating
digits $2s,s$ do have the required bulk period two modulo $3s$. But the
initial leading and trailing digits are $s,0$, so the next leading digit
is $s+c\le s+1$, while the prescribed next phase starts with $2s$. For
every $s\ge2$, $2s>s+1$, again contradicting the first transition.
Only $s=1$, the original base four, survives this literal transfer.

These arguments exclude exactly these phasewise digit maps. They do not
exclude a changed collection of boundary words or a different period in
the same target bases.

## 8. Reproduction, verification, and the next proof target

Run from the repository root:

```bash
python3 scripts/analyze_one_run_boundaries.py
python3 -m unittest tests.test_one_run_boundaries -v
```

The nine focused tests include 2,880 independent digit-reversal comparisons
over bases 2, 3, 4, 6, 10, 12, 17, and 36; empty boundaries, zero padding,
both extreme digits, composite-base denominators, and negative $r$; the
known control and its reference coefficients; scale independence of the
boundary transition; a genuine isolated palindrome parameter; rejection
of invalid coefficient domains; and extreme-digit monotonicity.

The implementation reports a recurrence only after exact boundary equality,
positive parameter growth, and universal nonpalindromicity on one common
domain. A finite trace without return is not an infinite certificate.
No separately supplied scalar seed is bound to the generic report, and
this is exact rational verification in Python, not a proof-assistant kernel.

The next structural target is the autonomous boundary map (13) for an
admissible nonextreme bulk cycle. One can search or reason over its return
map after $\operatorname{ord}_M(2)$ steps, seeking either an invariant
bounded region of boundary states with a growing return or a quantity
that prevents return. The base-four example shows that the full boundary
period can exceed the bulk period. The extreme-digit argument supplies
one successful monotonicity obstruction, but an analogous obstruction or
construction for general nonextreme boundaries is still missing.
