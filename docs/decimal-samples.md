# A logarithmic lower bound with coefficient four for decimal waiting times

**English** · [简体中文](decimal-samples.zh-CN.md) · [Topic index](topics.md)

Choose a uniformly random $D$-digit decimal integer. Let $T(n)=n+R_{10}(n)$, where $R_{10}$ reverses the digits without padding. Let $\tau$ be the first palindrome time, possibly infinite. Both [conventions for time zero](positive-steps.md) satisfy the following bound.

**Theorem.** Put $\gamma=(99999/10000)^{1/4}$. For every integer $t\ge0$,

```math
\Pr(\tau\le t)
\le 2^{-\left\lfloor
\frac{\max(0,\lfloor D/2\rfloor-1)}{\lceil 32\gamma^t\rceil}
\right\rfloor}.
```

For example, at one million digits the probability of a palindrome through step 12 is at most $2^{-15}$. The same bound holds through step 24 at one billion digits. The logarithm below is taken **of the digit count**. Since $\gamma^4<10$,

```math
\Pr\!\left(\tau\le4\log_{10}D\right)\longrightarrow0.
```

Indeed, at this time the exponent in the first bound grows at least as a positive constant times $D^{1-\log_{10}(9.9999)}$ for sufficiently large $D$. The exponent of $D$ is only about $0.000004343$. The limit can be very slow. The same proof works for every fixed coefficient below $4/\log_{10}(9.9999)$. This improves the [previous coefficient of eleven sixths](decimal-typical.md). It does not give an infinite avoidance result for a fixed integer such as 196.

The idea is to read digit pairs only until the next step is determined to miss. Short protected intervals can be joined across fresh random digits. We bound the expected length needed at every depth, uniformly over the possible histories of growth in width.

## 1. What a finite interval determines

Number pairs from the ends inwards, starting at zero. Let $q_i$ be the sum of a pair. The carries $c_i,h_i$ cross cut $i$ in opposite directions. Write $d_i,u_i$ for the resulting low and high digits and $e$ for the growth bit. A prime denotes the next row.

```math
q_i+c_i=10c_{i+1}+d_i,\qquad
q_i+h_{i+1}=10h_i+u_i,\qquad
q'_{i+e}=d_{i+e}+u_i.
```

Call $q_i\ne9$ a **stop**. At such a position $c_{i+1}=h_i$ is 1 exactly when $q_i>9$. A word with stops at $a<b$ determines the new sums at $a+1,\ldots,b-1+e$, independently of either exterior. To **trim** a word, use its first and last stops and retain exactly this range. Fewer than two stops give an empty result. Extending a word on the right preserves all outputs already produced.

For local calculations the growth bits are prescribed. Any exterior carries may be used to complete the rows. When $e=1$ the new sum at position zero may also be set arbitrarily. No assertion is made that every such choice is a decimal orbit. The retained values agree with every genuine completion with those bits.

For $t$ prescribed bits, a **marker** consists of a finite block and intervals $[L_j,R_j]$ at times $0\le j\le t$ with stops at both ends. Its final interval is a single chosen stop. The intervals obey

```math
L_j<L_{j+1}\le R_{j+1}<R_j+e_j.
```

If the last trimmed word contains a stop, choose its leftmost stop. The preceding trims supply the intervals. Two disjoint markers determine the entire word between their chosen stops. Use the left boundary of the first and the right boundary of the second at each earlier time. This also allows another round of trimming. The [interval proof](../formal/SampleTrace.lean) and [joining lemma](../formal/SampleOuter.lean) use the same column equations.

## 2. The information across a random gap

Reserve pair zero. All the other complete, disjoint pairs of a uniform integer consist of two independent uniform digits. Between successive markers read fresh pairs up to and including the first unequal pair. Then read either zero or one extra pair by an independent fair coin. The mean cost of this gap is $K=10/9+1/2=29/18$ pairs.

Let $v$ be the word strictly between the two chosen stops **at time $t$**, and write $\ell(v)$ for its length. Conditional on the two local marker blocks, with positions measured within each block, the following 18 labels are equiprobable.

```math
\left(\ell(v)\bmod 2,\quad
\sum_{x\in v}x\bmod9\right).
```

The coin makes the length parity fair. Now fix everything in the gap except the values of the first unequal pair. Among its 90 possibilities, exactly ten give each residue of the sum modulo nine. This variation survives every step. Here is the transport argument.

Compare two fillings. At row $j$ take $a=R_j$ of the left marker and $b=L_j$ of the right. Write $G_j$ for the sum of the entries strictly between $a$ and $b$. Add the low columns on $(a,b]$ and the high columns on $[a,b)$. Modulo nine, the carries telescope. The remaining carry term $c_{a+1}-c_{b+1}+h_b-h_a$ vanishes at the stops $a$ and $b$.

```math
\sum_{a<i\le b}d_i+\sum_{a\le i<b}u_i
\equiv 2G_j+q_a+q_b\pmod9.
```

For $e_j=1$ the left side sums the next row on $(a,b]$. For $e_j=0$ it sums that row on $(a,b)$ plus $u_a+d_b$. Moving to the new open gap adds only columns fixed by the two markers, after accounting for the two half columns in the flat case. For example, if the flat step adds position $a$ to the gap, its missing digit $d_a$ is fixed on the left. At $b$ the missing digit $u_b$ is fixed on the right. Subtraction therefore gives

```math
\Delta G_{j+1}\equiv 2\Delta G_j\pmod9.
```

Multiplication by two permutes residues modulo nine. This proves the uniformity claim, including when the final stops are deep inside the original markers. See [column totals](../formal/SampleMass.lean), [moving boundaries](../formal/SampleWalls.lean) and `injective_gap` in the [trace proof](../formal/SampleTrace.lean).

### One extra restriction after growth

Initialize cut values $A_i=0$ and update them modulo eleven by

```math
\begin{aligned}
e=0:\quad A'_i&=2A_i+c_i+h_i,\\
e=1:\quad A'_{i+1}&=q_i+c_{i+1}+h_i.
\end{aligned}
```

At an increase the unused $A'_0$ can be fixed to zero. After an increase, $A_i+A_{i+1}\equiv q_i\pmod{11}$ holds at every interior position. Substitute the columns in the second formula to obtain it, then use the first to propagate it through flat steps. The cuts flanking a chosen stop are determined by the marker. At a flat step their old values and both incoming carries are known. At an increase the second formula only uses the preceding interval.

Store $a=(A_i+6)\bmod11$. Reading $q$ sends $a$ to $(q+1-a)\bmod11$. A gap must join the tag just after its left stop to the tag just before its right stop. We use this [restriction](../formal/SampleTag.lean) only where the price table asks for it.

Complement every digit in a fresh block by $d\mapsto9-d$. Its sums change by $q\mapsto18-q$ and its carries by $c\mapsto1-c$. For the same prescribed bits, trims and stop positions are unchanged. After growth the tags change by $a\mapsto10-a$. The unequal-pair rule, the coin and selection of the leftmost stop respect this symmetry. Consequently the two orientations of each stop type are equiprobable. The [complement proof](../formal/SampleDual.lean) acts only on the interior block.

## 3. How many shorter markers suffice?

Fix a marker procedure for the first $t$ bits. To add a block $w$ of bits, read one such marker. Append gaps and fresh markers until the word at time $t$ from the first chosen stop through the latest, trimmed by $w$, contains a stop. Choose the leftmost one. The spanning intervals from Section 1 followed by the new trims give the longer marker.

Let $F$ be the expected number of pairs read by the original procedure and $N$ the number of shorter markers used. Reading a further marker is decided before reading its gap or its digits. Summing the expectations of the individual calls, including the $N-1$ gaps, gives

```math
F_{\mathrm{new}}+K=(F+K)\,\mathbb E N.
```

The table gives upper bounds $C_w$ on $\mathbb E N$. A 1 adds a digit. States count the live states of the word reader before taking the product with the cut tags. A dash means the tag is ignored. The last column tells when the first three types are averaged together.

| Bits | $C_w$ | States | Tags | Three types |
|---|---:|---:|---:|---|
| `0` | 2.429 | 8 | — | — |
| `1` | 2.059 | 14 | — | — |
| `00` | 4.000 | 48 | 11 | — |
| `01` | 3.378 | 80 | 11 | — |
| `10` | 3.278 | 136 | — | — |
| `11` | 3.317 | 184 | — | — |
| `000` | 6.817 | 298 | 11 | — |
| `001` | 5.643 | 358 | 11 | — |
| `010` | 5.590 | 658 | 11 | — |
| `100` | 5.064 | 710 | — | yes |
| `101` | 4.977 | 932 | — | yes |
| `1000` | 9.372 | 3310 | — | yes |
| `1100` | 9.223 | 7350 | — | — |

### Reading the word

For the empty bit string, the reader succeeds on the first non-nine. Prepend a bit by sending the output of one trim to the existing reader. Between consecutive stops remember the preceding stop's carry, the current stop and the length of the pending run of nines. When the next stop arrives, all new output digits are known. At a flat step include the current stop only when there is an earlier stop. At an increase begin one column later and include the next stop. Success persists when more symbols arrive.

The only unbounded emission is a run of 0, 9 or 18, possibly with an exceptional digit at each end. For each of the three symbols, starting from every state of the shorter reader, both programs check that repeatedly reading it reaches a fixed point. They retain a count one larger than the greatest number of transitions needed, allowing one digit to be consumed at a boundary. The finite reader is minimized by refinement of transition classes.

### Checking a continuation price

A state $i$ records the reader and the current cut tag if used. A type $a$ specifies a stop value below nine and its incoming tag if used. The opposite orientation uses the complementary value and tag. Let $B_a(V)_i$ charge one more marker and then a continuation cost. For each of the 36 combinations of orientation, parity and residue, take the largest $V_j$ obtainable by

1. reading **any finite gap** with these labels and compatible tags,
2. reading the new stop and finishing in live state $j$.

Charge zero continuation for success or an empty set of live possibilities. Average the 36 maxima, round **up** in units of $10^{-7}$ markers, and add one. The [price vectors](../results/decimal_samples.txt.xz) satisfy

```math
V_i\ge B_a(V)_i\qquad(\forall i,a).
```

A truncated procedure using at most $m$ additional markers therefore costs at most $V_i$ in expectation, by induction on $m$. Letting $m$ increase proves finite mean and almost sure termination. The bound includes histories that choose later types adaptively before the next label is drawn. In the ordinary rows of the table charge one for the first marker and use the largest $V_i$ after its stop.

For the three designated rows, pre-sample three independent markers of the same law, even if the last goes unused. Given their unoriented types $a,b,c$, charge one for the first, then use $B_b(B_c(V))$ at its two possible orientations and average. Each gap label is still uniform when these types are fixed. The ordered types have the same law under all six permutations. Average the six bounds first, then take the largest result over the 165 multisets. For `1000` this gives 9.3715805 in place of 9.5351098 before rounding to the table.

### Two implementations of the gap check

[C++](../scripts/decimal_samples.cpp) centers every sum at nine. For each type it searches backwards from possible last transitions in order of decreasing terminal cost, recording the first visit to each state and label. It iterates integer prices until they close. [Python](../scripts/decimal_samples.py) builds the reader again using ordinary carries and checks **both** orientations directly. It verifies 1,684,134 inequalities. Here is why its smaller gap graph suffices.

Encode the label as the unique residue modulo 18 with the prescribed residues modulo 2 and 9. A letter $q$ contributes the odd residue $\delta$ congruent to $q$ modulo nine. Split the live graph into strongly connected components. Give each vertex an offset $z_i$ using a path inside its component. For an edge $i\to j$ define $d=z_i+\delta-z_j$. In component $U$ take $m_U$ to be the gcd of 18 and all its internal $d$ values.

For a gap starting at $i$, add $z_i$ to its label. Removing an internal first edge preserves the adjusted label modulo $m_U$. When leaving for component $W$, the difference of adjusted labels is $d$ modulo $\gcd(m_U,m_W)$. A backwards pass over the component graph thus bounds all possible gaps. It includes zero-length exits at each vertex. Any extra paths admitted by these congruences can only raise the bound.

## 4. Covering every growth history

The outer pair sum $s$ is between 1 and 18. If $h$ is the next inward carry at the high end, the first columns give

```math
e=\lfloor(s+h)/10\rfloor,\qquad
s'=\begin{cases}
2s+h & e=0,\\
1+(s\bmod10) & e=1.
\end{cases}
```

Allow either carry every time. After the first increase use these credits, in order of $s=1,\ldots,18$.

```text
36 33 27 19 26 18 14 16 19 10 10 15 11 23 17 16 10 13
```

Let $P(s)$ be the credit. For a prefix $u$ let $C(u)$ be the minimum product of table costs over all partitions into listed blocks. Starting at $s$, try to stop at the first nonempty prefix ending at $s'$ with

```math
C(u)^4P(s')\le P(s)\gamma^{4\ell(u)}.
```

All branches stop within eleven bits. At every earlier truncation, including the empty prefix, $4C(u)^4\le P(s)\gamma^{4\ell(u)}$. The [integer check](../results/decimal_samples.json) visits 588 internal nodes and 606 leaves. Restart at each paid prefix. The intermediate credits cancel, giving the truncation bound for **every** finite suffix after the first increase. [Lean](../formal/SampleCover.lean) checks a particular successful partition at each branch and proves the concatenation step without assuming optimality.

### Before the first increase

A flat step at least doubles $s$, so there are at most four initial zeros. For an empty history read until the first non-nine, with mean $10/9$. For the six short histories below, read independent pairs until the corresponding word reader succeeds. If 32 pairs are exhausted, discard them and restart. The bounds include the gap allowance $K$.

| Bits | `0` | `1` | `00` | `01` | `000` | `001` |
|---|---:|---:|---:|---:|---:|---:|
| $F+K$ at most | 5 | 4 | 8 | 7 | 9.5 | 10 |

If $p_j$ is the probability of no success after $j$ pairs, the expected cost before adding $K$ is $\sum_{j=0}^{31}p_j/(1-p_{32})$. Compute these probabilities by integer counts, giving letter $q$ multiplicity $10-\lvert q-9\rvert$ out of 100. For `0000`, `0001` and `00001` start with `000` and use the one-bit costs from Section 3.

For each possible first increase at step $k$ the resulting allowance $B$ satisfies $B^4P(s')\le4\cdot4^4\gamma^{4k}$, where $s'$ is the new outer sum. When $k=5$, only $s'=7,8,9$ are possible. Combining this with the truncation bound, and checking the all-flat prefixes separately, yields a procedure for every possible history with

```math
F_t+K\le4\gamma^t.
```

The [startup and schedule proof](../formal/SampleInit.lean) works with integer numerators throughout.

## 5. From predetermined bits to an actual integer

We have so far fixed the growth history **before** sampling the block. Conditioning all the digits on a long future history would invalidate the independence argument. Instead read a prefix of pairs from the outside, as follows.

* First skip the leading pair and find an unequal pair to rule out a palindrome at time zero.
* At time $j$, the first $j$ bits and outer sums are known. Choose the partition using just this history. Use new pairs to draw independent markers for that history until one chosen stop has $q>9$ and one has $q\notin\{0,11\}$. The same stop may do both jobs.
* The [one-step criterion](../formal/MarkerHit.lean) excludes a palindrome at $j+1$. A flat hit would require every pair sum below ten. A growing hit would require all sums in $\{0,11\}$.
* The right boundary of a marker is a stop in every earlier row. Therefore the high carries towards the outside, the next growth bit and the next outer sum are determined by the prefix already read. This is [`Gate.predict`](../formal/SampleOuter.lean). No test has looked into the unused pairs.

The two stop tests have probabilities $1/2$ and $p\ge1/2$ by complement symmetry. If their union has probability $u$, the expected number of markers to see both is $2+1/p-1/u\le3$. This follows by adding the two individual waiting times and subtracting the waiting time for the first success of either kind. The event that another marker is needed is decided before that marker is drawn.

For the expectation calculation, continue the input with an unlimited supply of iid pairs. Every finite prefix extends to a positive decimal integer of sufficient width, and all completions agree on the decisions already made. The expected number of new pairs required through time $t$ is at most

```math
\frac{10}{9}+12\sum_{j=0}^{t-1}\gamma^j
=\frac{10}{9}+12\frac{\gamma^t-1}{\gamma-1}
\le16\gamma^t,
```

since $\gamma>7/4$. This also works with any previously exposed outer pairs held fixed. Take a fresh chunk of $\lceil32\gamma^t\rceil$ pairs. Markov's inequality gives at least a one-half chance of finishing within the chunk, conditional on the exposed pairs. On failure use another disjoint chunk, keeping the exposed pairs fixed and starting the tests again. A single successful chunk suffices for the actual integer, regardless of how its remaining middle is filled. Multiplying the conditional failure bounds over complete chunks gives the theorem. The auxiliary coins do not change whether the integer actually hits a palindrome.

## 6. Verification and scope

* [Lean](../formal/Sample.lean) proves the column and boundary lemmas, transport of gap residues, tag and complement rules, exclusion for completions with the stated markers and the integer schedule bound. It also proves the [general continuation inequality](../formal/SamplePrice.lean) under its price hypotheses and the [three-type averaging lemma](../formal/SampleSum.lean) for finite multisets.
* The automata, bootstrap counts and numerical price hypotheses are finite computations. The probability argument, including independence at stopping times and passage to the limit, is given above. The [Lean receipt](../results/decimal_samples_lean.json) covers the stated formal parts. It does not certify the entire probability theorem.

The first command checks the compressed prices with Python alone. The second pair repeats the C++ search and compares it with the saved certificate. The last two commands run [controls](../tests/test_decimal_samples.py) and [replay](../scripts/proof_replay.py) the Lean proofs with `leanchecker` and `nanoda_bin`, including rejection of a damaged proof.

```sh
python3 -I -B scripts/decimal_samples.py
xmake -b decimal_samples
python3 -I -B scripts/decimal_samples.py --rebuild
python3 -B -m unittest tests.test_decimal_samples
python3 -I -B scripts/decimal_samples.py --proof build/replay-samples
```
