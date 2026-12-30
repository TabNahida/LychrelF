# Which decimal palindrome records can occur?

**English** · [简体中文](decimal-language.zh-CN.md) · [Topic index](topics.md)

**Exactly 9,360 records occur in 19 additions.** For any positive integer, write 1 for each palindromic output of decimal reverse-and-add and 0 otherwise. Continue through every visit. The initial integer is excluded. Count a word once, however many inputs produce it.

The maximum of eleven visits in 19 additions has a **unique timing**. The input 10000 realizes the following word.

```text
1111010011110001010
```

There is also a bound for **every** duration. If $Z_t(1)$ counts the words of length $t$, then

```math
Z_t(1)\le 1000\,(1.500548737809)^{t-12}.
```

The decimal in this formula is exact. Equality holds only for $t=12$. This fixes the best prefactor at this particular rate. We do not know the optimal rate.

## 1. The finite classification

The [witness file](../results/decimal_language.txt) gives one input for each 19-bit word. Shorter words are their prefixes since every trajectory continues. A word missing from the list is **minimally forbidden** if its prefix and suffix one letter shorter both occur. Every proper contiguous factor lies in one of the two.

| Steps | Words | New minimal exclusions | Most visits | Maximum frequency on local cycles |
|---:|---:|---:|---:|---:|
| 1 | 2 | 0 | 1 | 1 |
| 2 | 4 | 0 | 2 | 1 |
| 3 | 8 | 0 | 3 | 1 |
| 4 | 16 | 0 | 4 | 1 |
| 5 | 31 | 1 | 4 | 4/5 |
| 6 | 58 | 3 | 5 | 5/7 |
| 7 | 98 | 11 | 5 | 4/7 |
| 8 | 166 | 7 | 6 | 6/11 |
| 9 | 269 | 23 | 6 | 1/2 |
| 10 | 427 | 34 | 7 | 1/2 |
| 11 | 664 | 46 | 8 | 14/33 |
| 12 | 1,000 | 86 | 9 | 9/22 |
| 13 | 1,447 | 135 | 9 | 13/33 |
| 14 | 2,056 | 188 | 9 | 13/36 |
| 15 | 2,896 | 236 | 9 | 6/17 |
| 16 | 3,995 | 349 | 10 | 1/3 |
| 17 | 5,401 | 488 | 10 | 19/63 |
| 18 | 7,167 | 675 | 11 | 3/10 |
| 19 | 9,360 | 889 | 11 | 2/7 |

For instance, `11111` is impossible. At length six only `110011`, `110111` and `111011` need new exclusions. In all, [two searches](../results/decimal_language_exclusions.json) rule out **3,171** minimal words. Induction on length proves completeness. An unlisted word would contain a minimal missing factor. The integer just before that factor would realize it.

**What a local cycle means.** For each occurring word of length $h$, draw an edge from its prefix of length $h-1$ to its suffix of that length. Give the edge the last bit $e$. For a claimed maximum $a/d$, the verifier checks a cycle attaining it and a potential on **all** vertices satisfying

```math
P(v)-P(u)\ge de-a\qquad (u\to v).
```

Sum on any cycle for the upper bound. At length 19, repeating `111000101000000000001` gives the maximum $2/7$. Each 19-step window occurs on an actual orbit. **No integer can realize three repetitions.** Eighteen visits in 63 additions would give $254\cdot18>23\cdot63+2380$, violating the independent [frequency theorem](decimal-frequency.md). Conversely, arbitrarily long all-zero records exist by the [eleven-step family](end-recurrence.md). This does not provide a single start for the infinite zero word. See the [bounded-width condition](decimal-extension.md).

## 2. Why a finite search covers all input widths

Read pairs of digits from both ends towards the center, simultaneously at every time. For an addition let $q$ be the input pair sum, $d$ the width factor (1 or 10), $a$ the high offset with $-1\le a<d$, and $c$ the low carry bit. The next cut has offset and carry $a',c'$. Its output digits $H,L$ become the input pair of the next time row.

```math
q+10a=dH+a',\qquad q+c=L+10c',\qquad q^{+}=H+L.
```

At the exterior use $a=c=0$, allow both width factors independently and require positive leading digits, including at time zero. Choose the first input sum from 1 through 18. Inside, choose from 0 through 18. Each cut is determined by one of 26 triples per row and a bit recording any mismatch already seen. A visit requires every pair to agree. A zero requires an actual mismatch by the end.

Stop when the **initial** center is empty or a single digit. Later centers may be longer. For a center $x$ of width $m$, reverse in exactly $m$ places, keeping zeros. Test

```math
y=x+\mathrm{rev}_m(x)+c+a10^m,\qquad 0\le y<d10^m.
```

Compare $y$ with its fixed-width reversal and combine this with the mismatch bit. For one-digit initial inputs test the nine integers directly. The [peeling identity](../formal/LanguagePeel.lean) makes each removal reversible. [The path theorem](../formal/LanguageExact.lean) proves both directions for every horizon. Reaching the same state twice cannot unlock a new continuation. Thus exhaust a finite graph with no upper bound on the number of digit pairs. A resource limit stops the program with an error.

For some dense subwords of length 7 through 9 we only retain states both reachable from outside and able to reach a center. [The projection proof](../formal/LanguageSlice.lean) uses the fact that the width never shrinks. The shorter time window might start with a longer integer and need extra pairs to reach its own center. The [C++ search](../scripts/decimal_language.cpp) propagates input sums. The [Python audit](../scripts/audit_decimal_language.py) constructs its moves from the output digits and the next carry. They agree on the visited state count for every exclusion, totaling 2,776,249 states across the main searches.

## 3. Sharp constants valid for every length

Choose one of $b$ colors for each visit, with $b$ a positive integer. For the set $A_t$ of true records let $|w|_1$ count its ones. Define

```math
Z_t(b)=\sum_{w\in A_t} b^{|w|_1}.
```

The following table gives four bounds $Z_t(b)\le Z_j(b)\,r^{t-j}$, valid also at $t=0$. All displayed rates are exact rationals. In each row equality holds precisely at $t=j$.

| $b$ | $r$ | $j$ | $Z_j(b)$ |
|---:|---:|---:|---:|
| 1 | 1.500548737809 | 12 | 1,000 |
| 2 | 1.705032812880 | 11 | 12,331 |
| 3 | 1.844721441873 | 11 | 93,274 |
| 4 | 1.953666434601 | 12 | 999,505 |

**A graph for fixed windows.** For a window size $h$, forbid every minimal missing word of length at most $h$. Track the longest suffix that is a proper prefix of a forbidden word. When adding a bit, reject if a forbidden word ends here. Otherwise find the next suffix by deleting initial letters. Start at the empty word. Merge states with identical future languages by repeated refinement of successor pairs, keeping rejection separate. All states are reachable since proper prefixes of the minimal exclusions are allowed.

Each zero edge has weight 1 and each one edge weight $b$. Add weights of parallel edges. The matrix $T$ has sources as rows. Write $V_i=T^i\mathbf1$. With $s$ the starting state, $V_i(s)$ counts all locally legal colored words. It is at least $Z_i(b)$, with equality for $i\le h$. Omit the rejecting state or, equivalently, give it score zero at every length.

At $h=19$ keep **all 5,902 states**, including transient states. Write $r=p/q$ with $q=10^{12}$. The [verifier](../scripts/decimal_language.py) checks two finite families of integer inequalities for each row of the table.

```math
\begin{aligned}
qV_{513}&\le pV_{512},\\
q^i p^j V_i(s)&<p^i q^j V_j(s)
\quad(0\le i\le512,\ i\ne j).
\end{aligned}
```

The first comparison holds in every coordinate. Nonnegative matrix multiplication propagates it forever. The strict inequality at 512 therefore continues at every later time. The actual words attain the local count at $j\le19$, proving sharpness. [Lean verifies this induction](../formal/LanguagePeak.lean) conditional on recognition of the local language and the two finite checks. The decimal upper bounds in this section use neither preprint.

## 4. From finite windows to the true growth rate

Write $Z_{t,h}(b)$ for the count with only the window tests. Any true record can be split into two true records of prescribed lengths. The same holds for locally allowed records, so both counts are submultiplicative. Fekete's lemma gives the limits of their normalized natural logarithms. For each $h$, the local limit equals $\log\rho_h(b)$, where $\rho_h(b)$ is the spectral radius of the graph matrix. Indeed, any state is reached by a fixed prefix of positive weight. The sum of each row of $T^t$ is therefore bounded by the initial count with a fixed number of letters added to length $t$, hence by a constant times $Z_{t,h}(b)$ by submultiplicativity. Apply the spectral radius formula.

[The block inequalities](../formal/LanguageMass.lean) squeeze the actual growth rate from both sides.

```math
\begin{aligned}
Z_{mh}(b)&\le Z_{mh,h}(b)\le Z_h(b)^m,\\
P(b)&=\lim_{t\to\infty}\frac{\log Z_t(b)}{t}
=\inf_{h\ge1}\log\rho_h(b).
\end{aligned}
```

The limiting upper frequency has two similar descriptions. Put $A(t)=\max_{w\in A_t}|w|_1$ and let $\mu_h$ be the local maximum cycle mean. Then

```math
D=\lim_{t\to\infty}\frac{A(t)}t
=\inf_{h\ge1}\mu_h
=\lim_{b\to\infty}\frac{P(b)}{\log b}.
```

The maximum is subadditive. For fixed $h$, deleting cycles from any overlap path leaves a bounded number of letters, so $D\le\mu_h$. Average the number of visits over all cyclic windows for $\mu_h\le A(h)/h$. The last equality follows from $b^{A(t)}\le Z_t(b)\le 2^t b^{A(t)}$. Different inputs can maximize at different durations. None of these limits requires an infinite maximizing orbit.

## 5. Which parts use ATG and SAC?

**The following comparison uses the stated preprint theorems.** Label the colored records of length $t$ by a cyclic group of order $Z_t(b)$. The equality relation on two copies is its diagonal subgroup. The tensor has cut rank $Z_t(b)$ over every field. For two sites a unit distance apart in an ordinary spectral system on a whole Euclidean flat, the [ATG Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048) gives $\log_2 Z_t(b)$. The arbitrary labeling imposes no digitwise group structure on the records.

For the window matrix, delete sources and sinks repeatedly. This changes only zero eigenvalues and is used **only for asymptotics**. Let $N$ be its remaining size. For positive integers $u,v$, take the nonzero integer polynomial $F_{h,u,v}(z)=\det(uzI_N-vT)$. Use one axis, the rank-one reference lattice and the invertible shift $U$ obtained by the dyadic rank limit in [SAC II](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105). Its Mahler length theorem, followed by Jensen's formula, gives

```math
\begin{aligned}
\ell_{h,u,v}
&=\ell(\mathrm{coker}\,F_{h,u,v}(U))\\
&=N\log u+\sum_{\lambda}\log\max(1,v|\lambda|/u).
\end{aligned}
```

Sum over the eigenvalues of $T$ with multiplicity. The excess over $N\log u$ vanishes exactly when $\rho_h(b)\le u/v$. Rational thresholds and the window infimum now give

```math
P(b)=\inf\left\{\log(u/v):h,u,v\ge1,\ \ell_{h,u,v}=N\log u\right\}.
```

This recovers the limiting ATG value per letter after conversion to natural units. [Lean proves equality of the lower bounds](../formal/DecimalLanguage.lean) with explicit hypotheses for ATG, SAC, the integral, the spectral description of the finite windows and density of the rational log ratios. No root isolation is needed for this identity.

### Concrete changes at radius two

The first window sizes with $\rho_h(b)<2$ for $b=2,3,4$ are **13, 16, 19**, respectively. Local words can only disappear as $h$ increases. Each radius in the table is in the interval from the displayed lower endpoint to that endpoint plus $10^{-12}$. The column $r$ is the exponent in the content $2^r$ of $F_{h,2,1}$.

| $b$ | $h$ | $N$ | Lower endpoint | $r$ |
|---:|---:|---:|---:|---:|
| 2 | 12 | 260 | 2.003242667776 | 133 |
| 2 | 13 | 342 | 1.945762385819 | 164 |
| 3 | 15 | 690 | 2.040027971420 | 193 |
| 3 | 16 | 1,027 | 1.984236668483 | 234 |
| 4 | 18 | 1,762 | 2.002984540453 | 1,078 |
| 4 | 19 | 2,297 | 1.953666434600 | 1,377 |

Here is how to check the [arithmetic data](../results/decimal_language_spectrum.json) independently of the preprints.

1. Enclose the radius between the minimum and maximum entry ratios of $T^{513}\mathbf1$ to the strictly positive $T^{512}\mathbf1$. These are integer cross-multiplications.
2. For the three rows above 2, apply the [separated-disc test](decimal-entropy.md) to $T^k$ with $k=80,48,96$ respectively. Put $a=T^k\mathbf1$, $B_{ij}=(T^k)_{ij}a_j/a_i$ and let $s$ maximize $a_s$. Use the basis $16\mathbf1$ and the coordinate vectors except $e_s$. If $R_i$ is the sum of row $i$ of $B$, the pivot disc lies outside radius $2^k$ since $15R_s/16>2^k$. All other discs lie strictly inside by the following checked bound.

```math
\max_{i\ne s}\left(16|R_i-R_s|+\sum_j|B_{ij}-B_{sj}|\right)<2^k.
```

Thus there is exactly one eigenvalue of $T$ of modulus above 2, the positive Perron root. For the other three rows the upper endpoint already excludes all such roots.

3. Compute $\det(I-XT)=\sum_i c_i X^i$ by strongly connected components. Within a component, remove a vertex and multiply the smaller determinant by one minus the series of first returns to that vertex. This is the scalar Schur complement. Truncate after the degree given by the component size. The leading coefficient of $F_{h,2,1}$ is a power of two, so $r=\min_{c_i\ne0}(N-i+v_2(c_i))$.

Under SAC II, removing the content gives a primitive polynomial. Every finite reduction of its operator is invertible, yet its synthetic cokernel has length

```math
(N-r)\log 2+\max(0,\log(\rho_h(b)/2)).
```

For example, at weight four the excess drops from a strictly positive value at 18 steps to zero at 19. The comparison measures the abundance of possible observations. It does not specify an integer realizing an infinite record.

## 6. Reproduction and proof scope

The [Lean report](../results/decimal_language_lean.json) covers the path equivalence, restriction to a time interval and the counting lemmas unconditionally. The bound for every length uses finite graph hypotheses. The ATG and SAC comparison uses the external hypotheses above. The enumeration, the automaton, eigenvalue estimates, determinant calculations and the analytic proofs are outside Lean.

The default check reads the [classification](../results/decimal_language.json), verifies each witness, reconstructs the candidate exclusions, and checks cycles, radius brackets and uniform bounds. Run the second Python command to prove the exclusions by both searches and recompute the spectral data. The third replays Lean and Nanoda.

```bash
xmake -b decimal_language
python3 -I -B scripts/decimal_language.py
python3 -I -B scripts/decimal_language.py --native --audit --spectrum
python3 -I -B scripts/decimal_language.py --lean
python3 -B -m unittest tests.test_decimal_language
```
