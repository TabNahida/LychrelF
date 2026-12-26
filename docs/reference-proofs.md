# Reference proofs and reproduced constructions

**English** · [简体中文](reference-proofs.zh-CN.md) · [Topic index](topics.md)

This note preserves the explicit derivations used while developing the
research tools. All numerals inside word formulas are written most
significant digit first. The core implementation stores digit tuples in
the opposite order. A power on a digit denotes repetition, not numerical
exponentiation; ordinary algebraic formulas use the usual meaning of powers.

For a base $b\ge2$, define

```math
T_b(n)=n+R_b(n),
```

where $R_b$ reverses the canonical base-$`b`$ numeral. Any leading zeros
created by reversal do not affect its integer value. A seed proved to avoid
palindromes forever is a Lychrel number in that base. Finite computation
alone cannot establish this conclusion.

## 1. Binary seed 22: an explicit four-phase induction

This is a reproduction of a known construction, not a new result. The
references are [Klaus Brockhaus's proof in the OEIS material](https://oeis.org/A058042/a058042.txt)
and [David Radcliffe's four-phase account](https://radcliffe.dev/pdf/binary-reverse-add-22.pdf).
Their parameter conventions can differ from the one used below.

For every integer $k\ge2$, define the following binary words. A repetition
of length zero is the empty word, so the formulas include $k=2$.

```text
A_k = 10 1^k 01 0^k
B_k = 11 0^(k-2) 1 000 1^(k-2) 01
C_k = 10 1^k 01 0^(k+1)
D_k = 11 0^k 1 0 1^(k-1) 01
```

### Reversal and exact values

Reversing the displayed words, removing only initial zeros, gives

```text
R(A_k) = R(C_k) = 10 1^k 01
R(B_k) = 10 1^(k-2) 000 1 0^(k-2) 11
R(D_k) = 10 1^(k-1) 0 1 0^k 11
```

Put $q=2^k$. Expanding place values gives the following integer
polynomials. These identities apply to all allowed $k$, not just to
computed instances.

| Phase | Value $P(q)$ | Reversal value $R(q)$ |
| --- | --- | --- |
| $A_k$ | $12q^2-3q$ | $12q-3$ |
| $B_k$ | $12q^2+9q-3$ | $12q^2-15q+3$ |
| $C_k$ | $24q^2-6q$ | $12q-3$ |
| $D_k$ | $24q^2+6q-3$ | $24q^2-12q+3$ |

For example,

```math
\begin{aligned}
A_k
&=2\cdot2^{2k+2}+(2^k-1)2^{k+2}+2^k\\
&=12q^2-3q.
\end{aligned}
```

The stem `10 1^k 01` is a palindrome with value $12q-3$.
Appending $k$ or $k+1$ zeros gives $A_k$ or $C_k$, respectively,
while their reversals both recover the stem. This explains why the two
reversal entries are identical despite different original word lengths.

### Closure and exclusion of every palindrome

Adding the two entries in each table row establishes

```math
A_k\longrightarrow B_k\longrightarrow C_k\longrightarrow D_k
\longrightarrow A_{k+1}.
```

In the last transition the sum is

```math
48q^2-6q=12(2q)^2-3(2q),
```

which is $A_{k+1}$ because incrementing $k$ replaces $q$ by $2q$.

Every phase is nonpalindromic: $`A_k,C_k`$ begin with `1` and end with `0`;
$`B_k,D_k`$ begin with `11` and end with `01`, so their second and
penultimate digits disagree. The latter argument also covers the empty
blocks at $k=2$.

The seed enters the family through the following exact finite prefix:

| Step | Integer in decimal | Binary numeral |
| --- | --- | --- |
| 0 | 22 | `10110` |
| 1 | 35 | `100011` |
| 2 | 84 | `1010100` |
| 3 | 105 | `1101001` |
| 4 | 180 | `10110100` = $A_2$ |

The first, third and fifth words have unequal endpoints. The second and
fourth have unequal second and penultimate digits. Thus the prefix contains
no palindrome. Induction through the four-phase closure proves that 22 is
a binary Lychrel number. It also proves that every $`A_k,B_k,C_k,D_k`$ is
one, giving infinitely many examples.

The automatic canonical RLE detector starts this particular seed at step 6,
with $C_2$. Its representation requires every run length to stay positive;
empty variable blocks in $B_2$ cause adjacent runs to merge. The detector's
later entry point and rotated phase order describe the same eventual family.
`verify_binary_family` performs finite regression checks of the displayed
formulas; its successful status is not the inductive proof itself.

## 2. Base-four seed 318: a six-phase induction

The bounded seed scan recovered this orbit and the exact polynomial checker
certified it. No claim is made that the construction is new or that 318 is
minimal. The integer seed is decimal $318=10332_4$. Its first eight
reverse-and-add steps, displayed in base four, are

```text
10332 -> 100233 -> 1032300 -> 1131201 -> 2213112
      -> 10332300 -> 11322201 -> 22211112 -> 103323000
```

The last word is $A_0$. For every integer $m\ge0$, define

```text
A_m = 10 3^(m+2) 23 0^(m+3)
B_m = 11 0^(m+1) 312 3^(m+1) 01
C_m = 22 0^(m+1) 131 3^(m+1) 12
D_m = 10 3^(m+3) 23 0^(m+3)
E_m = 11 0^(m+1) 3222 3^(m+1) 01
F_m = 22 0^(m+1) 2111 3^(m+1) 12
```

The displayed groups are concatenated words. Where adjacent groups have
the same digit, the canonical RLE representation combines their lengths.

### Reversal and exact values

The reversed words, with initial zeros deleted where necessary, are

```text
R(A_m) = 32 3^(m+2) 01
R(B_m) = 10 3^(m+1) 213 0^(m+1) 11
R(C_m) = 21 3^(m+1) 131 0^(m+1) 22
R(D_m) = 32 3^(m+3) 01
R(E_m) = 10 3^(m+1) 2223 0^(m+1) 11
R(F_m) = 21 3^(m+1) 1112 0^(m+1) 22
```

Put $q=4^m$. Place-value expansion gives

| Phase | Value $P(q)$ | Reversal value $R(q)$ |
| --- | --- | --- |
| $A_m$ | $81920q^2-320q$ | $3840q-15$ |
| $B_m$ | $81920q^2+3520q-15$ | $81920q^2-1600q+5$ |
| $C_m$ | $163840q^2+1920q-10$ | $163840q^2-2240q+10$ |
| $D_m$ | $327680q^2-320q$ | $15360q-15$ |
| $E_m$ | $327680q^2+15040q-15$ | $327680q^2-5440q+5$ |
| $F_m$ | $655360q^2+9600q-10$ | $655360q^2-10880q+10$ |

For an explicit derivation of the first row, `10` and `23` have base-four
values 4 and 11. The run of $m+2$ threes has value $4^{m+2}-1$. Therefore

```math
\begin{aligned}
A_m
&=4\cdot4^{2m+7}+(4^{m+2}-1)4^{m+5}+11\cdot4^{m+3}\\
&=65536q^2+(16384q^2-1024q)+704q\\
&=81920q^2-320q,\\
R_4(A_m)
&=14\cdot4^{m+4}+(4^{m+2}-1)4^2+1\\
&=3584q+256q-16+1=3840q-15.
\end{aligned}
```

All remaining rows follow by the same finite geometric-sum expansion.

### Closure and exclusion of every palindrome

Adding each row proves

```math
A_m\to B_m\to C_m\to D_m\to E_m\to F_m\to A_{m+1}.
```

The final sum is

```math
1310720q^2-1280q=81920(4q)^2-320(4q)=P_A(4q).
```

The words $`A_m,D_m`$ have different first and last digits. The words
$`B_m,E_m`$ have second digit `1` and penultimate digit `0`. The words
$`C_m,F_m`$ have second digit `2` and penultimate digit `1`. Thus no phase
can be a palindrome for any allowed parameter.

In the finite prefix, words with different endpoints are immediately
nonpalindromic. The other four words (`1131201`, `2213112`, `11322201`,
`22211112`) have different second and penultimate digits. This checks every
prefix state. Induction proves that 318 never reaches a base-four palindrome.
The full machine-readable entry path and symbolic family certificate are in
[`results/base4_318_certificate.json`](../results/base4_318_certificate.json).

## 3. Other published benchmark families

[MathPages preserves David Seal's January 1996 constructions](https://www.mathpages.com/home/dseal.htm)
for bases 4, 11, 17 and 26, together with representative cycles. The current
reference inputs are transcriptions of those examples. Uppercase and
lowercase letters represent the same digit; `A=10`, `G=16`, `L=21`, and
`P=25`. In particular, the `L` in the base-26 source is a letter, not `1`.

The spaces below mark source blocks and are not part of the numeral.

| Base | Source representative, most significant digit first |
| --- | --- |
| 4 | `103320200023 22 302333113230` |
| 11 | `1246277 A A170352495681825A5026571A506181864A5143171 0 0872542` |
| 17 | `10023AB83E3B983CFGEC556G4G010 00 0FGCG10FG505GF020CGF GG GG11G4F655DDGGB299B3D38BB320G` |
| 26 | `1N5ELA6C PP P6E7 00 0D59ME5N` |

| Base | Initial digits | Structure period | Digit growth per period | Source parameter |
| --- | --- | --- | --- | --- |
| 4 | 26 | 6 | 3 | The representative's central run has two `2`s; source $n=0$ |
| 11 | 58 | 6 | 2 | $n=1$ |
| 17 | 82 | 6 | 2 | $n=2$ |
| 26 | 24 | 4 | 2 | $n=2$ |

The base-four source's original notation places an additional fixed `2`
on each side of its $n$-digit variable block; this explains the apparent
parameter difference. The base-four source example above is much longer
than seed 318 and is not identified with that seed by its base or period
alone. Structural equivalence requires a separate exact check.

All four selected source representatives enter their detected affine RLE
families at step 0. The test suite checks the next published cycle and a
72-step trajectory, recovering periods 6, 6, 6 and 4. These finite checks
guard against transcription errors. The proof-bearing step independently
checks the following conditions:

1. Every phase is a canonical run word with positive initial lengths and
   nonnegative integer growth rates.
2. With $q=b^m$, its value and reversed value are expanded as exact
   rational-coefficient polynomials $`P_j(q),R_j(q)`$.
3. Every coefficient of $`P_j+R_j-P_{j+1}`$ vanishes; the final phase uses
   $P_0(bq)$, expressing $m\mapsto m+1$.
4. Every possible palindrome parameter is excluded exactly. Canonical RLE
   words are palindromes precisely when their run digits are symmetric and
   all mirror run-length equations hold simultaneously. Inconsistent
   equations, a nonintegral root, a negative root, or an unequal constant
   mirror pair excludes every integer $m\ge0$.
5. The exact seed prefix is recomputed, contains no palindrome, and ends
   at the complete first phase word at parameter zero.

The resulting symbolic certificate is independent of the number of sampled
cycles. It uses exact Python integer and `Fraction` arithmetic, rather than
a separate formal theorem-prover kernel. Successful recertification of a
published construction is not a new mathematical discovery.

[`results/known_examples.json`](../results/known_examples.json) preserves the
full templates, phase polynomials, zero transition differences, palindrome
exclusion reasons, and entry certificates for bases 2, 4, 11, 17 and 26.
The binary entry is the Brockhaus/Radcliffe benchmark described in Section 1;
the other four are the Seal examples. None of these representatives carries
a claim of minimality or a classification of all Lychrel families in its base.

## Bibliography and reproducible artifacts

- Klaus Brockhaus, binary reverse-and-add proof, [OEIS A058042 supporting material](https://oeis.org/A058042/a058042.txt).
- David Radcliffe, [binary reverse-and-add construction for 22](https://radcliffe.dev/pdf/binary-reverse-add-22.pdf).
- David Seal, January 1996 reverse-sum constructions, [transcription and representative cycles on MathPages](https://www.mathpages.com/home/dseal.htm).
- [`lychrelf/binary.py`](../lychrelf/binary.py): explicit binary polynomial formulas and finite regression checks.
- [`lychrelf/examples.py`](../lychrelf/examples.py): exact published seed transcriptions and provenance.
- [`lychrelf/certificates.py`](../lychrelf/certificates.py): exact family identity and nonpalindromicity checks.
- [`lychrelf/proofs.py`](../lychrelf/proofs.py): seed entry checks.
- [`results/multibase_1_1024_steps300.json`](../results/multibase_1_1024_steps300.json): bounded scan that recovered the shorter base-four example.

These arguments concern the specified bases. They do not establish the
existence of a decimal Lychrel number.
