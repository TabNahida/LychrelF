# A 53-step decimal return with 55,143 matching digits at each end

**English** · [简体中文](decimal-53-record.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** After 53 additions [this 110,299-digit integer](../results/decimal_55143.txt) grows by 21 digits. Only its middle changes. Its first and last 10,000 digits recur at every multiple of 53 through round **4,785**. Replacing its entire 13-digit middle by **any** finite string still guarantees **4,576** such rounds.

## 1. The first round

Write the input as $P X Q$, with $P$ and $Q$ each 55,143 digits long. With $T$ denoting decimal reverse-and-add, $T^{53}(P X Q)=P Y Q$ as digit strings.

```math
\begin{aligned}
X&=8159285829608,\\
Y&=9336886646583669890664746466886340.
\end{aligned}
```

At the next pair the digits change from 8 and 8 to 9 and 0. Its sum drops from 16 to 9. Thus the exact depth is 55,143 for both digit agreement and opposite-sum agreement.

For **each** $21145\le d\le55143$ and $1\le p\le53$, there exists a positive integer whose first and last $d$ digits return after $p$ steps if and only if

```math
8\mid p,\qquad\text{or}\qquad 11\mid p,\qquad\text{or}\qquad 12\mid p,\qquad\text{or}\qquad p=53.
```

The same test holds for the outer $d$ sums. The [classification through step 52](decimal-exterior.md) supplies the other cases. The new input extends the known range for 53 from [50,036](decimal-100m.md) to 55,143. This gives a lower bound on the greatest possible depth at 53. The [34-step example](decimal-depth.md) shows why the uniform test starts at 21,145.

## 2. Persistence and failure

One round means 53 additions. Compare both ends with the original input at every round. The second column counts consecutive successful rounds, stopping at the first failure. The third gives a lower bound valid simultaneously for all replacements of $X$, including the empty string.

| Digits on each side | Given input | Any middle |
|---:|---:|---:|
| 50,000 | 537 | 514 |
| 40,000 | 1,602 | 1,533 |
| 21,145 | 3,599 | 3,442 |
| 10,000 | 4,785 | 4,576 |
| 1,000 | 5,740 | 5,484 |

At round two both matching lengths drop to 55,132. At round 4,785 both are 10,001. At round 4,786 they are 9,990 and 9,991. In round 5,844 the first and last digits both change, but their sum still agrees. In round 5,845 even that sum changes. [Through round 7,000](../results/decimal_53_record_rounds.json) the input has reached 258,457 digits without a palindrome in any of the 371,000 additions.

## 3. A family at every width from 110,286

Fix the first and last 10,000 digits. For the next 45,143 pairs keep only the sum $q$ of the two digits. There are $\min(q+1,19-q)$ ordered splits for each pair. Allow an arbitrary middle of length $r\ge0$. Multiplying the split counts and the $10^r$ choices for the middle gives more than

```math
1.68\cdot 10^{30110+r}.
```

All these inputs of width $110286+r$ avoid palindromes from time zero through step **296,022** and retain the 10,000 digits at each end for at least 4,576 rounds. The third opposite sum is 13, so none starts as a palindrome. For fixed $r$ and middle, changing the splits leaves the first image unchanged.

For the uniform guarantee, start with 55,143 known sums and use the [carry calculation](decimal-guard.md). Keep at most 12 additional inner sums per possible continuation. When there are more than 16,384 continuations, shorten every continuation at the inner end, merging duplicates until the limit holds. Allow both inward-boundary carry values. This retains every possible input. Both verifiers examined 1,141,863,885 continuations, counting repetitions. Seven pairs remain protected at the last step. The guaranteed lengths for rounds 4,576 and 4,577 are 10,001 and 9,990. The calculation does not decide the optimal guarantee.

## 4. Verification and scope

[Lean](../formal/DecimalReturn55143.lean) proves the exact first round and agreement of the two ends. [Export replay](../results/decimal_53_record_lean.json) checks the same declarations in Lean and Nanoda. [Python](../scripts/decimal_53_record.py) recomputes the integer additions, the next differing sum and the absence of palindromes in this round.

The longer checks are finite computations. [CPU and CUDA](../scripts/decimal_53_rounds.py) agree byte for byte on the orbit and every round comparison. A second implementation checks the protected pairs. None of these computations establishes infinite avoidance or concerns the orbit of 196.

```sh
python3 -I -B scripts/decimal_53_record.py
python3 -I -B scripts/decimal_53_record.py --lean
xmake -j 3 decimal_orbit decimal_guard audit_decimal_guard
python3 -I -B scripts/decimal_53_rounds.py --record
xmake -b cuda_orbit
python3 -I -B scripts/decimal_53_rounds.py --record --cuda
python3 -B -m unittest tests.test_decimal_splices
```
