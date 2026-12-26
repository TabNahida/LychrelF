# Counting base-five trajectories that never meet

**English** · [简体中文](quinary-orbits.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** The [base-five existence proof](quinary.md)
starts with one number. Here we count trajectories that have
**no common value**, even after taking different numbers of steps.
Every counted trajectory contains a positive number of the specified
length that avoids palindromes from time zero.

| Digits | One center, proved in Lean | Twelve exterior paths, finite certificates |
|---:|---:|---:|
| 1,622 | | 1 |
| 1,772 | 1 | 11 |
| 1,887 | 6 | 18 |
| 2,000 | 286 | 301 |
| 2,500 | 216,578,917 | 216,579,947 |
| 3,000 | **100,017,707,001,094** | **100,017,707,237,414** |
| 10,000 | more than $2.57\times10^{93}$ | more than $2.57\times10^{93}$ |

The columns overlap. Each gives a lower bound. The [first report](../results/quinary_codes.json)
and [combined report](../results/quinary_paths.json) give the full integers.
The separate [preimage estimate](paired-preimages.md) counts individual
starting numbers and allows them to merge.

## 1. A 57-digit center

Take line 3 of the [digit file](../results/quinary_digits.txt).
Leave the first and last 858 digits in place. The remaining 57
digits form the following word $M$.

    002241430201232041034000034233243001034104014310143013230

Call the new integer $Z(u)$ when the center is replaced by $E(u)$.
For a binary word $u$, complement digits by $d\mapsto 4-d$ and use

```math
E(\epsilon)=M,\qquad E(0u)=0\,E(u)\,4,\qquad
E(1u)=M\,\overline{E(u)}\,M.
```

The [switch construction](switch-codes.md) applies to all 22
[normalized phases](../formal/QuinaryLetters.lean). The overflow and
carry strings are `0010010101100100010111` and `1110001101010100110010`.
Let $T=T_5$. Each round adds five initial zero letters. Moreover,
for any two codes and arbitrary nonnegative iteration counts,

```math
\begin{aligned}
T^{22}Z(u)&=Z(0^5u),\\
T^t Z(u)=T^s Z(v)
&\iff t\equiv s\pmod{22}\ \text{ and }\
  0^{5\lfloor t/22\rfloor}u=0^{5\lfloor s/22\rfloor}v.
\end{aligned}
```

Only phase zero ends in `30`. From a meeting continue to the next
phase zero. The other trajectory must be there as well. Reading
the code at this long phase proves necessity, and the return rule
proves sufficiency. Equivalently, the trajectories meet precisely
when removing the leading zeros leaves identical tails and the
numbers removed agree modulo five.

**The extra digit.** The preceding phase has 1,772 digits before
coding. Its step into phase zero changes the short center to a
long one, leaving the code unchanged. This lets us start one
digit earlier for **every** code. At 3,000 digits it raises the
available weight from 613 to 614.

## 2. Counting by weight

The weights of 0 and 1 are 1 and 57. A word of weight $k$ with
$j$ switches has $k-56j$ letters. The five largest available
nonnegative weights have distinct residues modulo five. Equal
weights require identical codes to meet. Since no digit length is
skipped, the following count works at every $D\ge1772$.

```math
F_m(k)=\sum_{0\le j\le k/m}\binom{k-(m-1)j}{j},\qquad
N(D)=\sum_{i=0}^4 F_{57}\left(\left\lfloor\frac{D-1772}{2}\right\rfloor-i\right).
```

An empty sum is zero. The [Lean proof](../formal/QuinaryCodes.lean)
uses the recurrence for $F_m$ and the [five-weight argument](../formal/SwitchRange.lean).
The [kernel report](../results/quinary_codes_lean.json) covers the
theorem at arbitrary length and the two largest displayed examples.
The Python verifier checks the binomial sums independently.

## 3. Two independent places to insert digits

In line 1 of the digit file keep the original paired insertion
of $k$ fours and $k$ zeros at distance 623 from each end. Also
insert $n$ copies of the [two 726-digit blocks](../results/quinary_loop.txt)
at distance 389 from each end, first line on the high side, second
line on the low side. Both are written most significant first.
Write $W(n,k)$ for the resulting integer. Then

```math
\begin{aligned}
|W(n,k)|&=1622+1452n+2k,\\
T^{22}W(n,k)&=W(n,k+5),\\
T^t W(n,k)=T^s W(m,l)
&\iff n=m\ \text{ and }\ 22k+5t=22l+5s.
\end{aligned}
```

The [two-parameter proof](../formal/QuinaryOrbit.lean) uses the
phase marker and reads the outer repetitions before comparing
lengths. In particular, changing the exterior parameter really
changes the trajectory. The [shorter entrance](../formal/QuinaryEntrance.lean)
reaches $W(n,k)$ after 23 steps and has length $1611+1452n+2k$.
This provides the earlier starting length independently of the
57-digit construction.

## 4. Combining twelve exterior paths

For the same 22 overflow bits, the [C++ search](../scripts/quinary_search.cpp)
keeps the [exterior cuts](paired-periods.md) that can continue for
two more layers, relaxing time closure in the second. It identifies
complementary interior cuts and records which edges change orientation.
There are 9,592,215 retained states with 9,602,096 transitions and 41
neutral cuts up to complement. We use four of the neutral choices,
each with a witness for both center parities. A second search from
these cuts reconstructs the eight reference centers.

Keeping the paths to these choices gives 5,191 vertices and 5,204
transitions. Removing complete laps leaves twelve paths. Six allow
repetition. Each lap complements the part still to be inserted.
Two successive laps restore its orientation, explaining the
726-digit blocks in Section 3. Here $w$ is the width of **one**
end, $l$ the extra width of that end per lap and $m_0,m_1$ the
switch widths for even and odd initial centers.

| # | $w$ | $l$ | $m_0$ | $m_1$ |
|---:|---:|---:|---:|---:|
| 1 | 623 | 363 | 377 | 463 |
| 2 | 858 | 0 | 169 | 57 |
| 3 | 985 | 0 | 377 | 463 |
| 4 | 1197 | 363 | 211 | 151 |
| 5 | 1221 | 363 | 211 | 151 |
| 6 | 1235 | 0 | 453 | 471 |
| 7 | 1605 | 0 | 211 | 151 |
| 8 | 1663 | 988 | 211 | 151 |
| 9 | 1703 | 0 | 211 | 151 |
| 10 | 1825 | 0 | 377 | 463 |
| 11 | 2429 | 988 | 377 | 463 |
| 12 | 2501 | 988 | 377 | 463 |

**Verification at every width.** The [Python verifier](../scripts/quinary_search.py)
uses the literal digits. For each parity of the lap count $n$ it
checks three successive values of $r=\lfloor n/2\rfloor$ and verifies
that the same two-lap block is inserted in each phase at every
increment of $r$. Each of the 22 additions is a quadratic identity
in $5^{2lr}$, since a two-lap block is inserted on each side.
Likewise, for the ordinary padding parameter $k$ it checks 0, 1
and 2, sufficient for quadratics in $5^k$. The two insertions are
nested. Checking the grid therefore gives the identity in both
variables. With no lap only the latter check is needed.

Equivalently, after removing the ordinary padding, the four local
identities of the switch construction hold for all lap counts.
The center is fixed at each parity of $n$, and the exterior
identities are affine in $5^{2lr}$. The first six pairs witness a
mismatch in every phase, and `30` again singles out phase zero.
Arbitrary switch codes can now be used at every lap count.

**Why the counts add.** In phase zero read the two ends together,
one pair at a time from the outside. No two different choices of
path and lap count spell the same sequence or a prefix of one
another. This is checked by a finite automaton. Split each repeatable
path by parity, with a loop for two laps. Pair two copies and read
only matching labels, keeping a bit recording whether the paths
have diverged. After divergence neither copy can reach a terminal
while the labels still match. The check uses 47,733 states, 18
terminals and 241,752 reachable states of the product.

A meeting thus determines the path and lap count by continuing to
phase zero. Length parity determines the center choice. Continue
if necessary to a long phase for decoding. The same argument as
in Section 1 distinguishes five successive weights for each choice.
For an odd center use the preceding short phase, as in Section 2.
For an even center use phase zero itself. The combined count is

```math
\sum_{\text{rows}}\sum_{e=0}^{1}\sum_n\sum_{j=0}^{4}
F_{m_e}\left(\left\lfloor D/2\right\rfloor-w-ln-(m_e-1)/2-j\right).
```

Use $n=0$ when $l=0$, otherwise all $n\ge0$ with a nonnegative
argument. These counts concern only the stated constructions.
They do not classify all return paths, centers or Lychrel numbers.

## 5. Reproduction

The following commands replay the proofs and the combined calculation.
For either family, select a representative of a specified length by
a zero-based index, without enumerating any earlier integers.
The final example asks for the last representative in the combined
3,000-digit count.

```sh
python3 -B -I scripts/quinary_loop.py --lean
python3 -B -I scripts/quinary_codes.py --lean
python3 -B -I scripts/quinary_codes.py --count 3000
python3 -B -I scripts/quinary_codes.py --seed 3000 0
xmake quinary_search
python3 -B -I scripts/quinary_search.py --search
python3 -B -I scripts/quinary_search.py --count 3000
python3 -B -I scripts/quinary_search.py --select 3000 100017707237413
```
