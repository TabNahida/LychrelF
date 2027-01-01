# The first 200 million additions from 196

**English** · [简体中文](decimal-checkpoint.zh-CN.md) · [Topic index](topics.md)

Write $x_0=196$ and $x_{t+1}=x_t+R_{10}(x_t)$, where $R_{10}$ reverses the decimal digits without padding. **No $x_t$ for $0\le t\le200000000$ is a palindrome.** The last integer has **82,782,773 digits**. This is a finite calculation. It leaves open whether 196 ever reaches a palindrome.

Count equal pairs of digits from the outside in, stopping at the first difference. The maximum is **43 pairs**. Only $x_{21917038}$ and $x_{105958266}$ attain it. In both, pair 44 differs. The [first interval](../results/decimal_far.json) and the [second interval](../results/decimal_checkpoint.json) both include $x_{100000000}$. Its two outermost sums are 18 and 17, so exactly one pair agrees. The combined histogram counts it once.

## 1. What survives a change of the middle?

Let $u=x_{100000000}$. Keep the first $d=18500000$ sums of opposite digits of $u$, in order from the outside. Choose **any** split of each sum into two digits and insert any $r\ge0$ middle digits. Leading zeros of the middle count. Each resulting integer is nonpalindromic and avoids palindromes for **100,000,000 further additions**. During these additions its width changes and first unequal pairs coincide step by step with those for $u$.

A sum $q$ has $\min(q+1,19-q)$ ordered splits. Sum 18 forces both outer digits to be nine. Sum 17 forces an unequal pair. Hence at width $37000000+r$ this construction gives exactly

```math
2^{14639480}3^{7233723}5^{3681380}7^{1791013}\,10^r.
```

With an empty middle this count has 11,945,042 digits, agreeing with the [independently checked split count](../results/decimal_middle_roots.json). The [root counts](decimal-middle-roots.md) also bound the proportion of these starts with a positive predecessor, separately for each fixed middle. The [62 million checkpoint](decimal-bridge.md) extends this guarantee to shorter inputs whose orbits later reach two separated copies of the reference.

## 2. Checking the two intervals and their overlap

| Step from 196 | Decimal digits | Outer pairs determined by the original $d$ sums |
|---:|---:|---:|
| 100,000,000 | 41,388,546 | 18,500,000 |
| 150,000,000 | 62,086,375 | 9,338,872 |
| 200,000,000 | 82,782,773 | 179,302 |

The [first 100 million steps](decimal-100m.md) supply the entire decimal integer $u$. For the next 50 segments of 2,000,000 additions each, the [pair program](../scripts/cuda_pairs.cu) records the carry boundaries and the [digit program](../scripts/cuda_orbit.cu) checks those boundaries while adding the full integers. Each segment starts from the previous full output. Both programs agree byte for byte on the growth bits, list of hits, histogram, first mismatch at every time and complete final integer. The second interval has 41,394,227 gains.

As a separate comparison, the [earlier 500 segments](decimal-chain.md) started from only 9,250,000 sums and used shorter references. The new run agrees on every growth bit and first mismatch in their 50 million additions. At step 150,000,000 it also agrees on all 88,240 retained digit pairs.

To cover changed middles, the [CPU verifier](../scripts/audit_decimal_guard.cpp) applies the [two-carry rule](decimal-guard.md) at every cut. It considers both incoming carries for each of 180,240,956,222 possible tail states, counting states separately at each step. If the set would exceed 6,144 entries, it drops the innermost symbol of every tail and merges equal prefixes until the set fits. Restarting at a segment boundary keeps only the known outer pairs. Both operations can add possibilities. Every first mismatch remains strictly inside the common part.

## 3. Consequences for later times

Set $U=200000000$. For 196 let $H(t)$ count palindromes at steps 1 through $t$ and $g(t)$ count gains since time zero. We have $H(U)=0$ and $g(U)=82782770$. The first 37 opposite sums at the endpoint give [joint price](decimal-trade.md) 2 and [frequency price](decimal-frequency.md) 32. Applying the two inequalities from time $U$ gives

```math
\begin{aligned}
H(t)+2g(t)&\le t-34434458 &&(t\ge U),\\
254H(t)&\le\max(0,23(t-U)+758) &&(t\ge0).
\end{aligned}
```

Here $34434458=U-2g(U)-2$ and $758=23\cdot32+22$. These bounds still permit future palindromes. The [infinite criterion](decimal-horizon.md) requires a guarantee at unbounded depths.

## 4. Reproduction

With no arguments the [driver](../scripts/decimal_checkpoint.py) checks only the consistency of the published summary and its links to the earlier results. For the full replay use a CUDA device, a fresh output directory and several gigabytes of free disk space. The first two runtime commands create the one-line decimal file for $u$. Skip them if you already have that file. The driver checks its length and SHA-256.

```sh
xmake -b cuda_pairs
xmake -b cuda_orbit
xmake -b audit_decimal_guard
xmake -b reduce_decimal_density
build/native/cuda_orbit 196 100000000 > build/orbit100.txt
sed -n 's/^last //p' build/orbit100.txt > build/point100.dec
python3 -I -B scripts/decimal_checkpoint.py --pairs build/checkpoint200 --endpoint build/point100.dec
python3 -I -B scripts/decimal_checkpoint.py --digits build/checkpoint200 --endpoint build/point100.dec
python3 -I -B scripts/decimal_checkpoint.py --verify build/checkpoint200 --endpoint build/point100.dec --jobs 12
```

Use `--resume` on a generation command to reuse complete local segments. The verification command reads both sets of transcripts and the cuts, repeats the CPU carry audit and compares the reconstructed report with the published one. The repository contains fingerprints and counts. The full transcripts stay local. The [conditional Lean theorem](../formal/MomentNine.lean) `DecimalMoment.at200` states the numerical orbit and carry hypotheses explicitly. See the [nine-step estimate](decimal-moment.md) for the root counts.
