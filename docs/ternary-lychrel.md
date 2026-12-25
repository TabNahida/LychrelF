# Infinitely many ordinary Lychrel numbers in base three

**English** · [简体中文](ternary-lychrel.zh-CN.md)

## 1. A short proof from one ternary string

Let $T(n)=n+\mathrm{rev}_3(n)$ on positive integers, using ordinary
base-three digits. A reversed string may start with zeros. We require
nonpalindromicity at time zero too. All digit strings below are written
most significant digit first.

**Theorem.** Let $W(k)$ be the following string with $k$ zeros inserted
at the first break and $k$ twos at the second.

    1022102
    002121001002222112121002222210011021211201001222221102122020001010012020
    2201000

For every integer $k\ge0$ it satisfies
```math
T^{20}(W(k))=W(k+6).
```
Every iterate is nonpalindromic. In particular the 86-trit integer
$47106480716982528063238617216632341636176$ (decimal) is Lychrel in
base three. The numbers $W(k)$ are unbounded.

**Proof.** Set $w_i=T^i(W(0))$ for $0\le i\le20$. Write $`w_i=X_i C_i Y_i`$
with $`X_i,Y_i`$ each seven trits long. Define
$`P_i(k)=X_i a_i^k C_i d_i^k Y_i`$ using the following five-row table,
repeated cyclically. Superscripts on digits mean repetition.

| $i\bmod5$ | $X_i$ | $Y_i$ | $a_i$ | $d_i$ | First unequal pair (outside = 1) |
| ---: | --- | --- | ---: | ---: | ---: |
| 0 | 1022102 | 2201000 | 0 | 2 | 1 |
| 1 | 1100201 | 1220201 | 2 | 0 | 2 |
| 2 | 2121122 | 0010212 | 2 | 0 | 4 |
| 3 | 1201200 | 2222201 | 0 | 2 | 2 |
| 4 | 1000112 | 0020222 | 2 | 0 | 1 |

For $x=3^k$, a run of $k$ zeros has value zero and a run of $k$ twos
has value $x-1$. Appending the run multiplies the preceding value by
$x$ and adds that run value. Each of $P_i(k)$ and the value of its
reversed string is therefore a polynomial in $x$ of degree at most
two. Leading zeros in the reversed string do not change this argument.
All forward words start with a nonzero trit.

The twenty equalities
```math
P_i(k)+\mathrm{rev}_3(P_i(k))=P_{i+1}(k),\quad 0\le i<20
```
hold at $k=0,1,2$ by integer addition. The following complete check
also verifies the table and the last string. The concatenations are
literal, so internal zeros and trailing zeros are preserved.

~~~python
def step(s):
    n = int(s, 3) + int(s[::-1], 3)
    t = ""
    while n:
        n, d = divmod(n, 3)
        t = str(d) + t
    return t

def P(s, i, k):
    return s[:7] + "02202"[i%5]*k + s[7:-7] + "20020"[i%5]*k + s[-7:]

seed = ("1022102"
        "002121001002222112121002222210011021211201001222221102122020001010012020"
        "2201000")
x = ["1022102", "1100201", "2121122", "1201200", "1000112"]
y = ["2201000", "1220201", "0010212", "2222201", "0020222"]
s = seed
for i in range(20):
    assert (s[:7], s[-7:]) == (x[i%5], y[i%5])
    assert s[0] != "0" and s[:7] != s[:-8:-1]
    t = step(s)
    for k in range(3):
        assert step(P(s, i, k)) == P(t, i+1, k)
    s = t
assert s == P(seed, 0, 6)
~~~

Three distinct arguments $1,3,9$ suffice for equality of quadratics.
Thus each intermediate step holds identically for every $k\ge0$.
Finally $P_{20}(k)=W(k+6)$ by the last string and the repeated row.
The fixed mismatches persist for every $k$. Induction proves the claim.

The [standalone checker](../scripts/verify_ternary.py) uses explicit
failures so it works with Python assertions disabled. A second proof
in [Lean](../formal/CodedLychrel.lean) establishes a stronger identity
by concatenation, using the actual division algorithm for the digits.
Neither verification requires a search or a bound on a future stopping
time.

## 2. A shorter entrance

In base three the following 63-trit seed is also Lychrel.

    100000010001120000000000100002202221112100220121122200120120100

Its decimal value is $381698223879930462812214215217$. After 55
additions it equals $W(5)$. To append this finite check to the
preceding proof, run

~~~python
s = "100000010001120000000000100002202221112100220121122200120120100"
for i in range(55):
    assert s != s[::-1]
    s = step(s)
assert s == P(seed, 0, 5)
~~~

This is an upper bound on the least ternary Lychrel number. It makes no
claim of global minimality. The starting decimal values in this note
specify integers. All reversals, including the finite entrance, are in
base three.


## 3. Arbitrary codes and distinct forward trajectories

Write $C$ for the fixed 72-trit middle of Section 1. Define three
pairs of blocks.

| Symbol | Left | Right |
| --- | --- | --- |
| 0 | 0 | 2 |
| 1 | 0021210010021212210202 | 2201012212201010012020 |
| 2 | 0010100120111012212200 | 2221212210211121001002 |

For a finite code $w$, put the first symbol's pair next to the ends,
the last symbol's pair next to $C$, with the other pairs nested in
order. The right blocks occur in reverse symbol order, keeping the
written order inside each block. Denote the resulting word, with the
seven-trit ends as before, by $U(w)$. In particular $W(k)=U(0^k)$.

**Theorem.** Every $U(w)$ is an ordinary ternary Lychrel number and
```math
T^{20} U(w)=U(000000\,w).
```
Two trajectories meet exactly when the codes agree after removing all
initial zeros and the two numbers of zeros removed agree modulo six.

**Proof of the identity.** The three-point check in Section 1 alone
does not prove this generalization. We use the following finite
insertion test. It also applies to the [base-six codes](base6-orbits.md).
All 20 rows are specified explicitly in the Ternary namespace of
[the Lean file](../formal/CodedLychrel.lean). They can also be
reconstructed by [column addition](../lychrelf/ternary.py) from
the initial word and its three single-letter insertions.

For step $i$ take the overflow bit $\delta_i$ and carry $c_i$ from
the cyclic strings 00111 and 11010 respectively. Put $e_i$ equal to
the parity of the number of earlier overflows since step zero, and set
```math
u_i=\delta_i(1-e_i),\qquad d_i=\delta_i e_i.
```
The unpadded center length is $72+e_i$. At each phase strip the
seven-trit ends and take out $`\lfloor\sum_{j<i}\delta_j/2\rfloor`$
padding pairs on either side of the center, one trit on each side
per pair. Doing this for the empty code supplies the core. The
same operation for each of the single-letter codes leaves one pair
of blocks around that core.

Use $`S(V)=[V]+[V^*]`$, where brackets denote value and the star string
reversal. With base $b=3$ write
```math
a=b^{u_i},\quad t=b^{d_i},\quad
U=(b-1)c_i u_i,\quad V=c_i,\quad F=1-c_i,\quad G=(b-1)F d_i.
```
For the successive unpadded middle words $M,N$ check
```math
b^{|M|}a=b^{|N|}t,\qquad
S(M)+U b^{|M|}+V=t[N]+F b^{|M|}+G. \qquad\text{(1)}
```
These are exact finite checks for each empty core. If a symbol
has blocks $x,y$ at the current step and $X,Y$ at the next, write
$`r=b^{|x|}`$, with the four lengths equal. The two identities
```math
[x]+[y^*]+F+Ur=Fr+a[X]+U,\qquad
[y]+[x^*]+rG+V=t[Y]+G+rV
```
imply (1) again for $xMy,XNY$ by expanding the two concatenations.
Induct on the code. Finally the exterior ends, denoted by the same
four lowercase and uppercase letters, satisfy
```math
[x]+[y^*]+F=a(t[X]+(b-1)c_i d_i)+U,\qquad
[y]+[x^*]=[Y]+rV.
```
Thus the full sum has those next ends and the predicted new middle.
When $d_i=1$ the additional digits around $N$ are $(b-1)c_i,G$,
precisely the next zero block. When $d_i=0$ there is no insertion.
The finite table satisfies every displayed equality. Six steps in
the twenty-step cycle insert a pair. All ends have the mismatches
of Section 1.

**Proof of separation.** If two trajectories meet, run both further
until the first reaches phase zero. Its first four trits determine
the phase modulo five. Odd total length excludes phases 5 and 15.
The central 72 trits at phase 10 differ from those at phase zero.
They always occupy the geometric center, even with arbitrary blocks
inserted. Thus the second trajectory is also at phase zero.

Decode the left part between the seven-trit prefix and the center.
Its third trit, defaulting to zero when fewer remain, distinguishes
the initial symbol. It is 2 for symbol 1 and 1 for symbol 2. For
symbol 0 it is zero, since any continuation of length at least two
starts with two zeros. Consume respectively 22, 22 or one trit and
repeat. Consequently the whole codes are equal at this meeting.
Full periods prepend six zeros at a time. This proves necessity,
and matching the shorter padding by full periods proves sufficiency.

## 4. Exact counts for the displayed code

Let $n$ count the inserted trit pairs. At length $86+2n$ the count
of displayed words and the number of distinct trajectories indexed
by **least** displayed weight have generating functions
```math
\frac1{1-x-2x^{22}},\qquad \frac{1-x^6}{1-x-2x^{22}}.
```
The second counts codes without six initial zeros. Both sequences
grow as $\Theta(\rho^n)$, where $(\rho-1)\rho^{21}=2$ and
$`1.136405<\rho<1.136406`$. The denominator has one simple zero of
least modulus by the triangle inequality and the presence of weight
one. This already supplies exponentially many nonmerging trajectories
without having to count preimages.

For ordinary integers that may merge, preserve every reflected sum
$q$ and split it into two trits in $`3-|2-q|`$ ways, with the leading
zero excluded. The outside sum one forces a mismatch. The three
block factors are 3, 331776 and 1327104. Distinct codes of equal
weight give disjoint sets, since their first images differ. The
generating function for these split counts is
```math
\frac{123834728448}{1-3x-1658880x^{22}}.
```
This is only one way of counting ancestors.

## 5. Reproduction and scope

~~~sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/verify_coded_orbits.py
lean +leanprover/lean4:v4.35.0 formal/CodedLychrel.lean
python3 -B scripts/verify_coded_orbits.py --lean
~~~

The last command requires that Lean release to be installed. The
Lean source needs only Std. It defines ordinary digits by Euclidean
division, proves the conversion back from canonical words, derives
the insertion lemma and constructs every subsequent ordinary
iterate. The proof of the 63-trit example joins the unpadded
phase-four word in 39 steps, then the family covers all remaining
times. The independent Python entrance instead follows it for
55 steps to $W(5)$.

The [kernel report](../results/coded_orbits_lean.json) checks the
axioms of 17 declarations, including arbitrary codes, exact periods
in the sense of the displayed return identities, separation for
normalized codes, unboundedness and the explicit examples in both
bases. It uses neither a native-code oracle nor Mathlib. The
[independent arithmetic report](../results/coded_orbits.json)
cross-checks every row of the certificate and the numerical
bounds in Section 4. The generating functions, minimum-period
searches and asymptotic estimates are separate mathematical
arguments. They are outside the Lean claims.
