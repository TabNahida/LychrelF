# Binary cores with two independent parameters

**English** · [简体中文](binary-core-dynamics.zh-CN.md) · [Topic index](topics.md)

This note derives a finite core map for binary reverse-and-add. The map
proves entire infinite trajectories from two fixed-width bit reversals.
Three explicit core constructions recover the five binary representative
families in the existing catalogue and introduce a second free parameter
besides the growing outer runs. One construction repeats a three-bit block.

The results below are proved by the displayed identities. The short-core
counts are finite enumeration results with an explicitly restricted scope.
**No novelty claim is made:** a literature comparison of these precise
parametrizations has not been completed. Nothing here proves a decimal
Lychrel number.

## 1. Notation and why the core is isolated

Words are written most significant digit first. Word exponents denote
repetition, including an empty word when the exponent is zero. Let
$\mathrm{rev}_{\ell}(w)$ reverse exactly $\ell$ bits, retaining
leading zeros when defining the reversed word. For example,
$\mathrm{rev}_4(1)=8$ and $\mathrm{rev}_5(1)=16$.

For a word $W$ of length $\ell$, with value $w$, define

```math
A_k(W)=10\,1^k\,W\,0^{k+1},\qquad k\ge2.
```

The core may begin with zero or one; its stated width is part of its
identity. Initially we require that its final bit is one, so $w$ is odd.
Write $B=2^\ell$, $q=2^k$, and $r=\mathrm{rev}_{\ell}(w)$.
Concatenating the blocks gives

```math
\begin{aligned}
A_k(W)&=((3q-1)B+w)2q
       =6Bq^2+2(w-B)q,\\
R_2(A_k(W))&=(rq+(q-1))4+1
       =4(r+1)q-3.
\end{aligned}
```

The reversed terminal zero run contributes no numerical value, but the
fixed width of $W$ must still be preserved. Set

```math
c=w-B+2r+2.
```

Because $w$ is odd, $1\le w\le B-1$ and
$B/2\le r\le B-1$. Consequently

```math
3\le c\le2B-1.
```

Thus $2c-1$ fits in exactly $\ell+2$ bit positions with leading zeros
allowed. Adding the preceding two expressions yields

```math
T_2(A_k(W))=6Bq^2+2cq-3.
```

## 2. The exact two-step core map

Let $V$ be the width-$`(\ell+2)`$ word representing $2c-1$, and put

```math
v=\mathrm{rev}_{\ell+2}(2c-1).
```

There is a concrete valid binary expansion of the first successor:

```math
H_k(W)=11\,0^{k-1}\,V\,1^{k-2}\,01.
```

Indeed, the initial `11` contributes $6Bq^2$; $V$ contributes
$(2c-1)q$; the last $k$ bits have value $q-3$. Their sum is exactly
$6Bq^2+2cq-3$. No carry assertion is being inferred from a sample.
Reversing this word gives

```math
R_2(H_k(W))=10\,1^{k-2}\,V^{\mathrm{rev}}\,0^{k-1}\,11.
```

The leading block `10` followed by $k-2$ ones has value $3q/4-1$.
It is shifted by $\ell+k+3$ places; the reversed core is shifted by
$k+1$ places. Hence

```math
\begin{aligned}
R_2(H_k(W))
&=(3q/4-1)8Bq+2vq+3\\
&=6Bq^2+(2v-8B)q+3,\\
T_2^2(A_k(W))
&=12Bq^2+2(c+v-4B)q.
\end{aligned}
```

Define the finite core map

```math
\boxed{\ F_\ell(w)=c+\mathrm{rev}_{\ell+2}(2c-1)-2B,\quad
c=w-B+2\mathrm{rev}_{\ell}(w)+2.\ }
```

If $`0\le F_\ell(w)<2B`$, let $W'$ be its width-$`(\ell+1)`$ word.
The preceding polynomial is precisely $A_k(W')$:

```math
T_2^2(A_k(W))=A_k(W').
```

The range condition matters. Some cores have an image outside that width;
for example, $W=11$ has $F_2(3)=10\ge8$. Such a case does not satisfy
this word-level closure. The algebraic two-step expression still holds.

### A finite criterion proving infinitely many steps

**Theorem.** Let $W$ be a width-$`\ell`$ odd core, and let
$f=F_\ell(w)$. If

```math
0<f<2B,\qquad f\equiv1\pmod2,\qquad
F_{\ell+1}(f)=2B+2w,
```

then, for every $k\ge2$,

```math
T_2^4(A_k(W))=A_{k+1}(W),
```

and $A_k(W)$ is a binary Lychrel number.

**Proof.** The first two steps give $A_k(W')$. Since $f$ is odd and
fits its width, apply the same derivation to $W'$. Its next core has
width $\ell+2$ and value $2B+2w$, exactly the word `1` $W$ `0`.
Therefore

```math
A_k(1W0)=10\,1^{k+1}\,W\,0^{k+2}=A_{k+1}(W).
```

Both even-indexed phases begin with one and end with zero. Both
odd-indexed phases have the displayed $H$ shape, beginning with `11`
and ending with `01`; their second and penultimate bits differ. None is
a palindrome, including at $k=2$. Induction on the four-step return
proves that no future phase is a palindrome. The lengths of $A_k(W)$
are $2k+\ell+3$, so these are distinct numbers as $k$ increases. $\square$

This is a sufficient test for a particular four-phase shell construction,
not a classification of all binary Lychrel numbers. It requires no
trajectory iteration and performs exact integer operations on the core.

## 3. A free three-bit block parameter

For every integer $m\ge0$, take

```math
W_m=(001)^m0001,\qquad W'_m=01(110)^m011.
```

Their lengths are $\ell=3m+4$ and $\ell+1$. The exact core identities are

```math
F_\ell(W_m)=W'_m,\qquad
F_{\ell+1}(W'_m)=1W_m0,
```

where applying $F$ to a word means applying it to its fixed-width value.
Thus $`A_k(W_m)`$ is Lychrel for **every independent pair**
$k\ge2$, $m\ge0$.

Here is the full calculation. Put $p=8^m$ and $B=16p$. The geometric
sum of the repeated block gives

```math
\begin{aligned}
w&=16(1+8+\cdots+8^{m-1})+1=(16p-9)/7,\\
r&=8p+4(1+8+\cdots+8^{m-1})=(60p-4)/7,\\
c&=(24p-3)/7.
\end{aligned}
```

For $m=0$, the geometric sums are empty, and all formulas remain valid.
The first central word and its reversal are

```math
\begin{aligned}
V&=000(110)^m101,& |V|&=3m+6,\\
2c-1&=(48p-13)/7,\\
V^{\mathrm{rev}}&=101(011)^m000,\\
v&=(304p-24)/7.
\end{aligned}
```

It follows that

```math
f=c+v-2B=(104p-27)/7,
```

which is the value of $01(110)^m011$. Reversal of that full word is
$110(011)^m10$, of value $r'=(180p+2)/7$. Its width has power
$B'=2B=32p$, so

```math
c'=f-B'+2r'+2=(240p-9)/7.
```

The second central word and its reversal are

```math
\begin{aligned}
V'&=1000(100)^m001,& |V'|&=3m+7,\\
2c'-1&=(480p-25)/7,\\
(V')^{\mathrm{rev}}&=100(001)^m0001,\\
v'&=(464p-9)/7.
\end{aligned}
```

Finally,

```math
F_{\ell+1}(f)=c'+v'-2B'
=(256p-18)/7=2B+2w.
```

The word $W'_m$ ends in one and has the required width, so all conditions
of the theorem hold. This proof uses the geometric-sum identity for an
arbitrary repetition count, rather than fitting a finite number of cores.

## 4. Balanced and adjacent run parameters

Two further core families are

```math
\begin{aligned}
E_s&=01\,0^s\,10\,1^s\,01,\\
D_s&=01\,0^s\,10\,1^{s-1}\,01,
\end{aligned}\qquad s\ge2.
```

Both give Lychrel numbers $`A_k(E_s)`$ and $`A_k(D_s)`$ for all independent
parameters $k\ge2$ and $s\ge2$. Their two-step core transitions are

```math
\begin{aligned}
E_s&\longmapsto1E_s\longmapsto1E_s0,\\
D_s&\longmapsto1\widetilde D_s\longmapsto1D_s0,\\
\widetilde D_s&=01\,0^{s-1}\,10\,1^s\,01.
\end{aligned}
```

The middle core in the adjacent-run family exchanges the lengths of the
zero and one runs; ignoring that change would give a wrong identity.

### 4.1. General core values before specializing

For $`W=01\,0^s\,10\,1^t\,01`$, concatenation gives

```math
\begin{aligned}
B&=64\,2^{s+t},\\
w&=16\,2^{s+t}+12\,2^t-3,\\
r&=48\,2^{s+t}-12\,2^s+2,\\
c&=48\,2^{s+t}+12\,2^t-24\,2^s+3.
\end{aligned}
```

These formulas do not themselves assert closure for arbitrary $s,t$.
The following fixed-width reversal identities establish the two stated
specializations.

### 4.2. Balanced runs: t = s

Put $p=2^s$. The needed quantities are

| Quantity | Exact value |
| --- | --- |
| $B$ | $64p^2$ |
| $w$ | $16p^2+12p-3$ |
| $r$ | $48p^2-12p+2$ |
| $c$ | $48p^2-12p+3$ |
| $v=\mathrm{rev}_{\ell+2}(2c-1)$ | $160p^2+24p-6$ |
| $f=c+v-2B$ | $80p^2+12p-3=B+w$ |
| $r'=\mathrm{rev}_{\ell+1}(f)$ | $96p^2-24p+5$ |
| $c'=f-2B+2r'+2$ | $144p^2-36p+9$ |
| $v'=\mathrm{rev}_{\ell+3}(2c'-1)$ | $272p^2+60p-15$ |
| $c'+v'-4B$ | $160p^2+24p-6=2B+2w$ |

To verify the two nontrivial reversals without an unstated carry argument,
the full width-$`\ell+2=2s+8`$ and width-$`\ell+3=2s+9`$ central words are

```math
\begin{aligned}
2c-1 &: \quad010\,1^s\,01\,0^s\,101,\\
2c'-1 &: \quad1000\,1^{s-2}\,0\,111\,0^{s-2}\,10001.
\end{aligned}
```

Expanding the first word gives $96p^2-24p+5$; expanding the second gives
$288p^2-72p+17$. Reversing their displayed blocks and expanding gives
exactly $v$ and $v'$ in the table. These are valid words at $s=2$:
zero-length repetitions simply disappear, and neighboring runs may merge.
Since $f=B+w$ has word `1` $E_s$, the required range and oddness are
immediate, and the last row proves the return identity.

### 4.3. Adjacent runs: t = s - 1

Again put $p=2^s$. Now

| Quantity | Exact value |
| --- | --- |
| $B$ | $32p^2$ |
| $w$ | $8p^2+6p-3$ |
| $r$ | $24p^2-12p+2$ |
| $c$ | $24p^2-18p+3$ |
| $v=\mathrm{rev}_{\ell+2}(2c-1)$ | $80p^2+30p-6$ |
| $f=c+v-2B$ | $40p^2+12p-3$ |
| $r'=\mathrm{rev}_{\ell+1}(f)$ | $48p^2-12p+5$ |
| $c'=f-2B+2r'+2$ | $72p^2-12p+9$ |
| $v'=\mathrm{rev}_{\ell+3}(2c'-1)$ | $136p^2+24p-15$ |
| $c'+v'-4B$ | $80p^2+12p-6=2B+2w$ |

The corresponding valid central words are

```math
\begin{aligned}
2c-1 &: \quad010\,1^{s-2}\,0111\,0^{s-1}\,101,\\
2c'-1 &: \quad1000\,1^{s-1}\,01\,0^{s-2}\,10001.
\end{aligned}
```

Their widths are $2s+7$ and $2s+8$, and their values are respectively
$48p^2-36p+5$ and $144p^2-24p+17$. Reversing them proves the listed
$v$ and $v'$. The value $f$ is that of `1` $\widetilde D_s$, which is
odd and fits the required width. This proves the second construction.

## 5. Relation to the five stored binary representatives

The correspondence below is an exact comparison of digit words with
`results/family_catalogue_1_1024.json`. It identifies a phase template;
the existing catalogue separately certifies each seed's finite entry path.

| Decimal seed | Core and phase correspondence |
| --- | --- |
| 22 | $W=01$; first stored phase is $A_{2+m}(W)$ |
| 77 | $W_0=0001$; first stored phase is $`A_{2+m}(W_0)`$ |
| 442 | $E_9$; first stored phase is $`A_{4+m}(E_9)`$ |
| 537 | $D_4$; first stored phase is $`A_{2+m}(D_4)`$ |
| 775 | $W_1=0010001$; second stored phase is $`A_{3+m}(W_1)`$ |

For the base core `01`, direct evaluation gives

```math
F_2(1)=5\quad(101),\qquad F_3(5)=10\quad(1010).
```

Thus it satisfies the same finite criterion. The wider constructions are
not collapsed to this one by the catalogue's existing phase-rotation and
integer-shift relation; they expose structure across the core itself.
The table alone makes no claim about disjointness of trajectories at all
possible parameters.

## 6. Exhaustive short-core enumeration and failed boundaries

The following counts enumerate **all words of the stated length beginning
with zero and ending with one** and satisfying the sufficient four-step
criterion. They count core words, not equivalence classes or original
seeds. Across widths 2 through 18, exactly 55 of the 131,071 tested cores
pass. All 55 also pass the independent affine-polynomial family verifier.
A failure means only that this particular criterion fails.

| Core length | Accepted cores |
| --- | --- |
| 2 | 1 |
| 3 | 0 |
| 4 | 1 |
| 5 | 0 |
| 6 | 0 |
| 7 | 1 |
| 8 | 0 |
| 9 | 1 |
| 10 | 2 |
| 11 | 2 |
| 12 | 2 |
| 13 | 4 |
| 14 | 4 |
| 15 | 5 |
| 16 | 8 |
| 17 | 10 |
| 18 | 14 |

Examples outside the three explicit parametrizations include the accepted
length-11 core `01010100101`. Further accepted cores indicate that these
three constructions are not an exhaustive solution to the finite criterion.
An exhaustive symbolic description of all accepted cores remains open in
this project.

The counts can be reproduced with only Python's integer arithmetic:

```python
def reverse_width(value, width):
    assert 0 <= value < (1 << width)
    return int(format(value, f"0{width}b")[::-1], 2)


def core_map(value, width):
    bound = 1 << width
    assert 0 < value < bound and value % 2 == 1
    c = value - bound + 2 * reverse_width(value, width) + 2
    return c + reverse_width(2 * c - 1, width + 2) - 2 * bound


def closes(value, width):
    bound = 1 << width
    first = core_map(value, width)
    return (
        0 < first < 2 * bound
        and first % 2 == 1
        and core_map(first, width + 1) == 2 * bound + 2 * value
    )


for width in range(2, 19):
    count = sum(closes(w, width) for w in range(1, 1 << (width - 1), 2))
    print(width, count)
```

Several boundaries prevent overgeneralization:

- An arbitrary odd core does not close. For example, `001` maps to
  `0111`, whose next image has value 26 rather than the required 18.
- A core image need not remain odd. For `011`, the first image is
  `1010`, so the second application of the odd-core theorem is unavailable.
- This restriction excludes some shells that nevertheless have the same
  four-step return. For example, `01011` maps to the even core `100010`.
  Word normalization gives
  $`A_k(100010)=A_{k+1}(0001)`$, and Section 3 then gives
  $`T_2^4(A_k(01011))=A_{k+1}(01011)`$. Thus this excluded core is the
  other even-indexed phase of the $W_0$ block family. The counts above
  must not be read as counts of every possible four-step shell.
- An image can exceed its proposed width, as in the `11` example above.
- In the finite grid $0\le s,t\le15$ for
  $`01\,0^s\,10\,1^t\,01`$, the criterion succeeds exactly when
  $s\ge2$ and $`t\in\{s-1,s\}`$. This is a finite observation;
  the document proves sufficiency for those two infinite subfamilies,
  but does not prove their necessity for all $s,t$.
- The restriction $s\ge2$ in the two run constructions is substantive:
  smaller parameters fail this criterion in that grid and would also
  make displayed repetition lengths negative.

## 7. Verification and next mathematical questions

The proof rests on exact concatenation identities and fixed-width reversal,
with no statistical inference. The implementation in
[`lychrelf/binary_cores.py`](../lychrelf/binary_cores.py) provides the
fixed-width map, the finite sufficient criterion, constructors for the three
free core families, complete affine phase templates, and exhaustive bounded
core enumeration. For example:

```python
from lychrelf.binary_cores import (
    block_core, certify_binary_core, classify_binary_cores, verify_binary_core,
)

core = block_core(3)
assert verify_binary_core(core)["status"] == "verified_binary_core"
assert certify_binary_core(core)["status"] == "verified_symbolic_family"
report = classify_binary_cores(18)
print(report["counts_by_width"])
```

The complete width-18 enumeration and a separate polynomial certificate
for every accepted core are saved in
`results/binary_core_catalogue_width18.json`. Regenerate them with:

```bash
python3 scripts/check_binary_cores.py
```

`verify_binary_core` applies the theorem of Section 2 to a fixed core.
`certify_binary_core` additionally passes its entire affine phase family to
the existing independent polynomial identity checker. Neither function
claims that an unrelated original seed reaches that family.

[`tests/test_binary_cores.py`](../tests/test_binary_cores.py) independently
checks the two-step integer identity for every odd core up to nine bits,
including cores rejected by the sufficient criterion. It also checks all
four digit-level transitions and nonpalindromicity for representative free
parameters, the fixed-width reversal formulas, all five catalogue
correspondences, exhaustive short-core counts through width 14, and exact
symbolic certification of every accepted core in that bounded enumeration.
These finite checks detect implementation and transcription mistakes; the
displayed derivations establish the universal parameter statements.

The most useful next questions are to describe the full accepted core
language, find longer core cycles with normalized shell offsets, and
understand whether a comparable finite core map survives in non-power-of-two
bases. The current map relies specifically on binary arithmetic; the
existence of these families does not supply a transfer theorem to base ten.
