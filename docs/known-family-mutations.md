# Mutations of the published base-11 and base-17 families

This investigation begins with David Seal's reference families, transcribed
in [the reference proofs](reference-proofs.md). It searches for shorter fixed
cores, different variable-run lengths, and a different recurrent mechanism.
The outcome is mixed: no different eventual cycle was certified in the stated
search, but a simultaneous digit-choice theorem gives 131,072 infinite
base-17 template families that enter the same known orbit after two steps.
Two other templates provide 76-digit base-17 seeds in that orbit's basin.

These are additional certified preimages of a known family. They are not a
new recurrent family, a minimality result, or evidence for a decimal Lychrel
number. No mathematical novelty is claimed.

All words below are most significant digit first. In base 17, `A` through
`G` represent decimal digits ten through sixteen. Position indices in the
proof are zero-based and are explicitly identified as most-first or
least-first. A word exponent means repetition.

## 1. Exact search space and the distinction between a fit and a proof

The starting templates split uniquely at their two growing canonical runs:

```text
Base 11:
P = 1246277
C = 170352495681825A5026571A506181864A5143171
S = 872542
N(m) = P A^(2+m) C 0^(2+m) S

Base 17:
P = 10023AB83E3B983CFGEC556G4G01
C = FGCG10FG505GF020CGF
S = 11G4F655DDGGB299B3D38BB320G
N(m) = P 0^(4+m) C G^(4+m) S
```

Here $m$ ranges over all nonnegative integers. Both reference families have
six phases and increase both variable-run lengths by one per cycle.

The scan generated the following proposals, then removed duplicate complete
canonical templates before testing them:

1. Replace one fixed digit by any other digit of the same base.
2. Delete any contiguous fixed substring of length one through twelve,
   wholly contained in one of $P,C,S$.
3. Delete one fixed digit from $P$ and one from $S$, at every pair of positions.
4. Delete any pair of distinct fixed digits from $C$.
5. Set the two initial variable-run lengths independently to one through eight.
6. Set the two growth slopes independently to zero through three, excluding
   the pair $(0,0)$.

Adjacent equal runs are merged by adding their initial lengths and growth
slopes. A leading-zero result is rejected, not treated as a shorter numeral
with a silently changed reversal rule. Each retained proposal receives at
most 24 exact symbolic edges. At every edge, values at $m=0,1,2$ suggest a
successor, but an exact rational polynomial identity must verify it. Every
visited phase must also be nonpalindromic for all $m\ge0$. Only a certified
parameter-shift recurrence authorizes an infinite-orbit result.

The reproducible results are:

| Mutation category | Base 11 candidates | Base 11 certified | Base 17 candidates | Base 17 certified |
| --- | ---: | ---: | ---: | ---: |
| Reference | 1 | 1 | 1 | 1 |
| One fixed digit | 539 | 0 | 1183 | 33 |
| Contiguous fixed deletion | 434 | 0 | 636 | 0 |
| Paired outer deletion | 36 | 0 | 546 | 2 |
| Paired core deletion | 780 | 0 | 153 | 0 |
| Variable initial lengths | 63 | 6 | 63 | 5 |
| Variable growth slopes | 14 | 2 | 14 | 2 |
| **Total** | **1867** | **9** | **2596** | **43** |

All 52 certified proposals have the same eventual affine tail as their
respective published reference, after the necessary parameter shifts and
resampling. In particular, slopes $(2,2)$ and $(3,3)$ give periods twelve
and eighteen; these simply traverse two or three copies of the six-phase
reference cycle. Treating the larger periods as new families would be wrong.
The script constructs the repeated reference cycle, scales its slopes, and
recertifies both sides before comparing them.

Base 11 had 840 changing-shape rejections and 1018 step-limit outcomes.
Base 17 had 1423 changing-shape rejections, 1107 step-limit outcomes, and
23 invalid-leading-zero proposals. A step-limit outcome leaves the question
open even within the affine-template framework. No proposal with unequal
growth slopes was certified in this bounded scan; this is not a theorem
excluding unequal-growth constructions.

## 2. A general two-step cancellation mechanism

Let $n$ have $L$ base-$b$ digits, let $y=T_b(n)$ have $L+1$ digits, and
number digits from the least significant end. Consider changing the input
digit at position $i$ by $s(b-1)$, where $s\in\{-1,1\}$, without changing
the canonical input length. Such a change exchanges zero and $b-1$.
Put $j=L-1-i$. The numerical change in the first sum is

$$
\Delta y=s(b-1)(b^i+b^j).
$$

The following signed digit correction has exactly that value:

$$
D_i=-s,\quad D_{i+1}=s,\quad D_j=-s,\quad D_{j+1}=s,                 \tag{1}
$$

with coincident positions added together. Indeed,

$$
-sb^i+sb^{i+1}-sb^j+sb^{j+1}
=s(b-1)(b^i+b^j).                                               \tag{2}
$$

Reflection within the **output width $L+1$** takes position $h$ to $L-h$.
Since $j=L-1-i$, reflection exchanges $i$ with $j+1$ and $i+1$ with $j$.
It therefore negates the correction vector:

$$
D_{L-h}=-D_h.                                                    \tag{3}
$$

For several input flips indexed by $a$, introduce independent Boolean
choices $\epsilon_a\in\{0,1\}$ and add their corrections:

$$
D_h(\epsilon)=\sum_a\epsilon_a D_{a,h}.                          \tag{4}
$$

Equation (3) remains true. If every corrected output digit
$y_h+D_h(\epsilon)$ lies in $\{0,\ldots,b-1\}$ and its leading digit
remains nonzero, these corrections describe an actual canonical numeral.
Reversal is then linear on this fixed-width digit vector, so

$$
\begin{aligned}
T_b(y+D(\epsilon))
&=y+D(\epsilon)+R_b(y)+R_b(D(\epsilon))\\
&=y+R_b(y).
\end{aligned}                                                    \tag{5}
$$

The notation $R_b(D)$ in (5) means linear reflection of a **signed fixed-width
vector**, not numerical digit reversal of a possibly negative integer.
The validity of the corrected digits is established before applying (5).

This proves two-step coalescence whenever the uniform digit bounds hold.
It does not by itself prove that the first two inputs are nonpalindromic;
that is a separate obligation below.

## 3. Seventeen independent choices in base 17

In the following three words, every occurrence of `*` independently denotes
either `0` or `G`:

```text
P_epsilon = 10*23AB83E3B983CF*EC556*4**1
C_epsilon = F*C*1*F*5*5*F*2*C*F
S_epsilon = 11*4F655DD**B299B3D38BB320G

N_epsilon(m) = P_epsilon 0^(4+m) C_epsilon G^(4+m) S_epsilon
```

There are five choices in $P$, nine in $C$, and three in $S$, giving
$2^{17}=131072$ different canonical words for each $m\ge0$. Their common
length is $L=82+2m$. Changing $m$ changes the length, so the construction
contains infinitely many distinct integers. The 17 choices do not introduce
a new independent unbounded length parameter.

The reference choice is the original $N(m)$ in Section 1. Its exact first
successor, obtained from the certified six-phase reference family, is

```text
Y(m) = 10025F52C00F41AFCFDB0AC544020 G^(4+m)
       FBD11GF4565EF21DCEG 0^(4+m)
       21444BB1BDFBEB23F0GC34E5210
```

The lines are concatenated. The fixed parts have lengths 29, 19, and 27,
so $Y(m)$ has $83+2m=L+1$ digits, as required by Section 2.

### 3.1. Affine locations, not sampled locations

The zero-based positions of all choices in their fixed parts are

| Fixed part | Choice positions |
| --- | --- |
| $P$ | 2, 17, 23, 25, 26 |
| $C$ | 1, 3, 5, 7, 9, 11, 13, 15, 17 |
| $S$ | 2, 10, 11 |

Their most-first positions in the complete input are respectively
$p$, $32+m+p$, and $55+2m+p$. Reflection gives the corresponding
least-first exponents $L-1$ minus these positions. Equation (1) then gives
every possible output correction column exactly as an affine function of
$m$.

For a candidate output column $a+vm$ and a baseline run with least-first
interval

$$
[u+wm,\;u'+w'm-1],
$$

the script checks all four inequalities

$$
a-u\ge0,\quad v-w\ge0,\quad u'-1-a\ge0,\quad w'-v\ge0.           \tag{6}
$$

They prove that the column stays in the same baseline run for **every**
$m\ge0$. Distinct affine columns are also compared: if their slopes differ,
their exact rational intersection must not be a nonnegative integer.
No such intersections occur here. Identically equal columns are combined
before bounds are computed. Thus future collisions cannot invalidate a
bound inferred from a different parameter.

### 3.2. Simultaneous digit bounds for all choices

At a column with baseline digit $d$ and correction coefficients $c_a$,
the exact extrema over all independent choices are

$$
d_{\min}=d+\sum_a\min(0,c_a),\qquad
d_{\max}=d+\sum_a\max(0,c_a).                                  \tag{7}
$$

The complete table is shown in reflected pairs. Digit values and intervals
in this table are ordinary decimal integers, so the legal interval is
$[0,16]$. The central column is listed once as a self-pair.

| Least-first column | Reflected column | Baseline digits | First corrected range | Reflected corrected range |
| --- | --- | --- | --- | --- |
| 2 | $80+2m$ | 2, 0 | 1–2 | 0–1 |
| 3 | $79+2m$ | 5, 2 | 5–6 | 1–2 |
| 15 | $67+2m$ | 11, 15 | 11–12 | 14–15 |
| 16 | $66+2m$ | 15, 12 | 14–16 | 11–13 |
| 17 | $65+2m$ | 13, 15 | 12–14 | 14–16 |
| 18 | $64+2m$ | 11, 13 | 10–11 | 13–14 |
| 23 | $59+2m$ | 4, 5 | 4–5 | 4–5 |
| 24 | $58+2m$ | 4, 4 | 3–5 | 3–5 |
| 25 | $57+2m$ | 1, 4 | 0–2 | 3–5 |
| 26 | $56+2m$ | 2, 0 | 0–2 | 0–2 |
| 27 | $55+2m$ | 0, 2 | 0–1 | 1–2 |
| $32+m$ | $50+m$ | 14, 16 | 14–15 | 15–16 |
| $33+m$ | $49+m$ | 12, 15 | 11–13 | 14–16 |
| $34+m$ | $48+m$ | 13, 11 | 11–13 | 11–13 |
| $35+m$ | $47+m$ | 1, 13 | 1–3 | 11–13 |
| $36+m$ | $46+m$ | 2, 1 | 0–2 | 1–3 |
| $37+m$ | $45+m$ | 15, 1 | 14–16 | 0–2 |
| $38+m$ | $44+m$ | 14, 16 | 14–16 | 14–16 |
| $39+m$ | $43+m$ | 5, 15 | 4–6 | 14–16 |
| $40+m$ | $42+m$ | 6, 4 | 4–6 | 4–6 |
| $41+m$ | $41+m$ | 5, 5 | 5–5 | 5–5 |

All other digits retain their baseline values. In particular, the leading
and final output digits remain one and zero; there are no leading-zero
ambiguities. The table proves the hypotheses of (5) simultaneously for all
choices, rather than checking each choice separately. Therefore

$$
\boxed{T_{17}^2(N_\epsilon(m))=T_{17}^2(N(m))
\quad\text{for every }m\ge0\text{ and every choice }\epsilon.}    \tag{8}
$$

Every initial word begins with `1` and ends with `G`. Every first successor
begins with `1` and ends with `0`. Neither can be a palindrome. From the
second successor onward, (8) identifies the trajectory with an exactly
certified reference family, all of whose phases are nonpalindromic. Hence
every $N_\epsilon(m)$ is a base-17 Lychrel number.

The full coefficient vector at each column, its symbolic distances from its
baseline run endpoints, and the reference cycle certificate are retained in
[`known_mutations_base17_boolean.json`](../results/known_mutations_base17_boolean.json).
The same script checks 111 selected `(parameter, mask)` cases using independent
integer reversal as a transcription regression. Those finite checks are not
the proof of (8); equations (1)–(7) and the complete bounds establish it.

## 4. Shorter boundary seeds and fixed-part deletions

Canonical affine RLE can change shape at a small parameter even when the
scalar trajectory enters a known family. This must not be confused with
failure of the actual reverse-and-add orbit.

For the original base-11 fixed parts, the equal-run template with run length
$r\ge2$ has a direct six-phase affine certificate. The 56-digit word with
$r=1$ takes six nonpalindromic steps to the $r=2$ word and is therefore also
proved. For the original base-17 fixed parts, the direct canonical certificate
starts at $r\ge3$. The 78-digit word with $r=2$ takes six nonpalindromic
steps to the certified $r=3$ word. These smaller representatives merely use
lower source parameters of the same known constructions.

Two paired fixed-part deletions were also certified in base 17. Keep $C$
unchanged, replace $S$ by

```text
S' = 1G4F655DDGGB299B3D38BB320G
```

and use either of the following prefixes:

```text
P'_1 = 10023AB83E3B983CFGEC556G401
P'_2 = 10023AB83E3B983CFGEC556G4G1
```

They delete, respectively, fixed prefix position 25 or 26 and fixed suffix
position zero from the original word. The two families

$$
M_{i,r}=P'_i\,0^r\,C\,G^r\,S',\qquad i\in\{1,2\},
$$

have certified nonpalindromic symbolic prefixes for every $r\ge3$ and
satisfy $T_{17}^6(M_{i,r})=N_r$, where $N_r=P0^rCG^rS$.
This equality has the same run length on the right; it does not assert that
the shortened fixed parts persist as a different six-phase cycle.

At $r=2$, each $M_{i,2}$ is a **76-digit** canonical base-17 numeral:

```text
10023AB83E3B983CFGEC556G40100FGCG10FG505GF020CGFGG1G4F655DDGGB299B3D38BB320G
10023AB83E3B983CFGEC556G4G100FGCG10FG505GF020CGFGG1G4F655DDGGB299B3D38BB320G
```

Each follows six exact nonpalindromic steps to $N_2$, then six more to the
certified $N_3$ family. The complete thirteen-word prefixes and exact family
certificates are saved in
[`known_mutations_base17_boundaries.json`](../results/known_mutations_base17_boundaries.json).
The base-11 boundary records are in
[`known_mutations_base11_boundaries.json`](../results/known_mutations_base11_boundaries.json).
These computations prove the specified scalar exceptions. They make no
claim that 76 is a minimum digit count for this basin or for base 17.

The cases below the certified boundary are explicitly searched for only
100 steps. Failure to reach the selected reference entry word within that
bound is recorded as unresolved; it is neither a proof of different future
behavior nor a proof that a palindrome eventually appears.

## 5. Reproduction and remaining mathematical question

From the repository root, run

```bash
python3 scripts/probe_known_mutations.py --output results/known_mutations.json
```

The command regenerates the bounded search, the Boolean-choice proof data,
and the small-parameter scalar certificates. All successful proposed cycles
are checked by exact polynomial identities. The main search artifact records
every accepted starting template, its full eventual phase proposal, and its
exact alignment with the published reference cycle.

The base-11 negative result and the base-17 convergence result point to a
useful distinction: modifying a known seed can enlarge its set of certified
preimages without changing the mechanism that sustains infinite growth.
The remaining structural target is a fixed core with a different proved
recurrent transformation, or an additional unbounded core parameter. This
scan has not obtained either of those results.
