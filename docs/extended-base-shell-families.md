# Complete four-phase shell families in bases 50, 98, and 146

The outer-shell arithmetic criterion and the exact core-return automaton
can be combined in bases **50, 98, and 146**. For each base, the explicit
words below and in the saved artifact prove a four-step nonpalindromic
family for every integer shell parameter $k\ge1$:

$$
T_b^4(A_k(W))=A_{k+1}(W).
$$

Here $T_b(n)=n+R_b(n)$ is ordinary reversal and addition in base $b$.
The first and last digits of every phase differ, which supplies the
nonpalindrome condition needed to iterate the identity indefinitely.

These are explicit constructions in the stated bases using the existing
shell architecture. No novelty, global minimality, or decimal Lychrel
existence claim is made. The stored $k=1$ seeds are proved Lychrel in
their respective bases; their decimal encodings are merely another way
to store those integers.

## 1. Combining two independently derived structures

The [outer-base criterion](outer-base-arithmetic.md) supplies a shortest
outer prefix $U$ through `scalar_criterion`. Its digits are checked by
`verify_original_equations`, which reconstructs the other three outer
words and directly verifies all four original outer identities. The
[core automaton](core-return-automaton.md) supplies an accepting core
path; the combining script recomputes its two map applications without
importing a core-map evaluation helper.

| Base | Outer prefix width $a$ | Core width $\ell$ | $k=1$ seed length | Even phase endpoints | Odd phase endpoints |
| ---: | ---: | ---: | ---: | --- | --- |
| 50 | 36 | 7 | 80 | 1, 47 | 49, 48 |
| 98 | 37 | 14 | 89 | 1, 95 | 97, 96 |
| 146 | 80 | 5 | 166 | 1, 143 | 145, 144 |

All arrays in this note list integer digits **most significant first**.
A value such as 143 is a single digit in base 146; arrays avoid ambiguous
alphabet conventions above base 36. Fixed widths, including internal
leading zeros, are preserved throughout.

## 2. Exact outer words

The three prefixes $U$ are:

```text
Base 50:
[1,47,5,38,23,4,39,21,8,31,35,28,42,16,18,13,23,3,
 41,17,16,17,15,19,11,25,47,6,36,25,48,4,40,19,12,24]

Base 98:
[1,95,5,86,23,50,93,10,76,43,12,71,51,92,12,72,49,96,
 4,88,19,58,77,42,14,67,59,76,44,10,75,45,8,79,37,24,48]

Base 146:
[1,143,5,134,23,98,93,104,82,126,40,66,13,117,57,32,
 79,131,30,84,121,50,46,53,39,67,11,121,49,48,49,47,
 51,43,59,27,89,111,70,6,131,29,86,117,58,30,83,123,
 46,54,37,71,3,137,17,110,71,4,135,21,102,85,120,52,
 42,61,23,97,95,100,90,110,72,2,139,13,118,55,36,72]
```

These arrays specify all other outer words exactly. Let $u$ be the value
of $U$, $D=b^a$, and $C=b^{a-1}$. Define

$$
p=D+C-1-u,\qquad
v=R_{b,a-1}\!\left(\frac{p-u-1}{b}\right),\qquad
t=v+R_{b,a}(u).                                           \tag{1}
$$

Use widths $a-1,a,a$ to represent $v,p,t$ as $V,P,Q$, respectively.
The quotient in (1) is an integer in $[0,C)$. The stored words obey
$C\le u,p<D$, $0\le v<C$, $0\le t<D$, and

$$
\begin{aligned}
p&=u+1+bR_{b,a-1}(v),\\
t&=v+R_{b,a}(u),\\
p+R_{b,a}(t)+1&=b(u+1),\\
R_{b,a}(p)+R_{b,a}(u)&=D.                                 \tag{2}
\end{aligned}
$$

The artifact retains the complete digit arrays of $U,V,P,Q$, their exact
integer values, and the scalar predecessor path producing $U$. Thus no
unrecorded outer search is required to reconstruct or check a family.

## 3. Returning cores and all intermediate central words

Let $W$ have width $\ell$ and value $w$. Recompute

$$
\begin{aligned}
z&=w+bR_{b,\ell}(w)+(b-1)-b^\ell,\\
f&=z+R_{b,\ell+1}(z)+1,\\
y&=f+bR_{b,\ell+1}(f)+(b-1)-b^{\ell+1},\\
g&=y+R_{b,\ell+2}(y)+1.                                  \tag{3}
\end{aligned}
$$

The following arrays are the exact results. $Z$ and $F$ have width
$\ell+1$; $Y$ has width $\ell+2$.

```text
Base 50:
W = [13,2,20,12,20,2,13]
Z = [12,15,22,32,32,22,16,12]
F = [24,31,45,15,14,44,31,25]
Y = [25,6,26,9,31,10,26,6,24]

Base 98:
W = [24,6,63,30,5,58,41,40,57,6,30,62,6,25]
Z = [24,30,68,93,36,63,0,83,0,62,36,93,68,31,24]
F = [48,62,39,88,73,27,1,68,1,27,73,89,38,61,49]
Y = [49,12,3,31,64,2,28,69,69,29,3,64,31,3,12,48]

Base 146:
W = [36,10,92,9,37]
Z = [36,45,102,102,46,36]
F = [72,92,59,58,91,73]
Y = [73,18,4,119,5,18,72]
```

All these arrays contain legal digits in their stated bases, and direct
integer arithmetic proves

$$
0\le z,f<b^{\ell+1},\qquad0\le y,g<b^{\ell+2},\qquad
g=(b-1)b^{\ell+1}+bw.                                    \tag{4}
$$

Thus the final width-$(\ell+2)$ core is exactly the digit $b-1$, then
$W$, then zero. Its arrays are also stored in the result. These explicit
finite identities establish core closure; the full accepting paths are
retained as additional provenance from the all-width core construction.

## 4. Four full word phases for every k >= 1

Put $M=b-1$, interpreted as a single digit. The exact phases are

$$
\begin{aligned}
A_k&=U\,M^k\,W\,0^k\,V,\\
H_k&=P\,0^{k-1}\,Z\,M^{k-1}\,Q,\\
C_k&=U\,M^k\,F\,0^k\,V,\\
J_k&=P\,0^{k-1}\,Y\,M^{k-1}\,Q.                          \tag{5}
\end{aligned}
$$

The powers in (5) denote repeated digit words. Empty repeats at $k=1$
are allowed. The outer equations (2), together with the width-valid
central equations (3)--(4), give

$$
A_k\longrightarrow H_k\longrightarrow C_k\longrightarrow J_k
\longrightarrow A_{k+1}.                                \tag{6}
$$

For clarity, write $q=b^k$ and retain $C=b^{a-1}$. The four word values
are the following quadratic polynomials:

$$
\begin{aligned}
A_k&=(u+1)b^\ell Cq^2+(w-b^\ell)Cq+v,\\
H_k&=p b^\ell Cq^2+(z+1)Cq+t-D,\\
C_k&=(u+1)b^{\ell+1}Cq^2+(f-b^{\ell+1})Cq+v,\\
J_k&=p b^{\ell+1}Cq^2+(y+1)Cq+t-D.                       \tag{7}
\end{aligned}
$$

Expanding concatenated words gives (7); reversing them and substituting
(2)--(3) gives each successor in (6). The last core is $MW0$, and
$A_k(MW0)=A_{k+1}(W)$ completes the cycle. This is an identity for all
$k\ge1$, rather than a conclusion inferred from sampled parameters.

The even phases have first/last digits $1,b-3$. The odd phases have
first/last digits $b-1,b-2$. For all three bases these pairs are unequal,
so no phase is a palindrome. Starting at any $k\ge1$, induction on the
four-step return proves that its entire reverse-and-add trajectory avoids
palindromes. In particular, the $k=1$ word in (5) is a concrete proved
Lychrel number in each stated base.

The artifact includes its full digit array and its decimal integer value.
The shorter word description (5) with the recorded $U,V,W$ specifies the
same integer exactly.

## 5. Independent polynomial certificates and their domain bounds

The existing polynomial orbit verifier receives the first coefficient
triple from (7). It independently derives four exact reversals, compares
all phase coefficients with (7), and certifies parameter growth one after
four steps, with no preperiod and no parameter-origin shift.

| Base | Certified period | Parameter growth | Polynomial verifier's sufficient minimum k | Direct word proof's minimum k |
| ---: | ---: | ---: | ---: | ---: |
| 50 | 4 | 1 | 44 | 1 |
| 98 | 4 | 1 | 52 | 1 |
| 146 | 4 | 1 | 86 | 1 |

The larger polynomial bounds come from its general block decomposition
and root exclusion procedure. They do not invalidate the direct $k\ge1$
word proof: that proof uses the specific shell widths and the stronger
fixed endpoint witnesses. Both bounds are retained with their actual
justifications in the saved data.

## 6. Reproduction and exact evidence

Run

```bash
python3 scripts/certify_extended_base_shells.py
```

The result is
[`results/extended_base_shell_families.json`](../results/extended_base_shell_families.json).
It contains all outer words, every central word, the four phase words at
$k=1$, scalar predecessor paths, core accepting paths, and full polynomial
certificates. No numerical samples are used to infer a transition formula.

As implementation checks, ordinary integer digit reversal verifies all
four transitions at $k=1,2,3,7,25$ in each base: 60 full-word transitions.
Another 24 phase checks compare the polynomial certificates with full
digit words at their reported domain boundary and at the next parameter.
Every sampled phase is independently checked for nonpalindromicity.

The infinite conclusion follows from (2)--(6) and the endpoint inequalities.
The finite checks independently audit the construction and its stored
certificates.
