# Four-step returns in 289 bases through 250,001

**English** · [简体中文](four-survey.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Exactly **289** bases from 2 through 250,001 admit the four-step identity below. Each admits a starting integer that avoids palindromes from time zero. This is a classification of a form of return. Other trajectories may exist in the excluded bases.

The [next interval](four-extension.md) raises the cumulative count to 419 bases through 500,001.

| How the word grows | 2–100,001 | 100,002–250,001 | Total |
|---|---:|---:|---:|
| One digit in a constant run | 5 | 6 | 11 |
| Two digits in a constant run | 25 | 37 | 62 |
| One digit on either side of a gap, complementary extremes | 135 | 81 | 216 |
| Distinct bases | 165 | 124 | **289** |

The last row of constructions includes the binary example. The three sets are disjoint in this range. The [earlier paired count](paired-short.md) of 160 covers the last two constructions in the first column. The [earlier single-run count](period-four.md) of 30 covers the first two. In particular their overlap has size 25.

The [new data](../results/four_survey.json) cover all 124 positive rows in the second column, plus three examples outside the survey in bases **406898, 732086, 1828994**. Six single-digit cases were already in the [index](bases.md), giving **121 additional bases**. The seven odd additions are **109803, 144001, 182251, 225003, 229501, 232427, 243201**. The largest seed here has 473,056 digits in base 245426.

## 1. Why three cases suffice

Allow fixed digit strings $X_i$, any number of nonempty blocks $U_i$ and integers $m,h\ge1$. Require canonical numerals and the identity for all sufficiently large $k$. A period need not be the shortest.

```math
W(k)=X_0 U_1^k X_1 \cdots U_m^k X_m,\qquad T_b^4 W(k)=W(k+h).
```

Take a subsequence to absorb $h$ into the blocks. In bases at least five the [growth inequality](universal-exterior-growth.md) leaves just one or two new digits. A single growing block of width two [reduces to a constant digit](periodic-bulk-dynamics.md). Two growing blocks must each have width one. The [interior carry argument](paired-short.md) leaves equal digits or complementary extremes. With equal digits, the [one-run reduction](paired-short.md) replaces the whole gap by the same digit without changing the exterior transitions. This is enough for existence even when the original gap was nontrivial. For the smaller bases use the [binary and small-base cases](six-returns.md) and the [paired classification](paired-periods.md).

For one run, the [denominator and rotation tests](period-four.md) give 62,668 digit choices with one overflow and 14,668 with two in the new interval. In the two-overflow case the schedule alternates. For complementary extremes, normalize one bit of the inner carries by complementation. This leaves eight cases per base, hence 1,200,000 cases. Each actual outside orientation must still be tested.

## 2. Independent distance checks

Both programs must finish every case. The [first exterior solver](../scripts/return_cuts.hpp) stores a product of possible overflow bits at each fixed offset. The [second](../scripts/four_inverse.hpp) works with individual choices. It starts with reverse layers and can switch to alternating between complete forward and reverse layers. The first intersection gives the shortest distance. If either frontier empties before they meet, no path exists at any width. A resource stop aborts the census.

The independent forward calculation groups one ordinary step and one overflow. For fixed carries, if the input sum is $q$, the next group's input is $2q+c$. Intersect the digit inequalities to get a closed interval of possible $q$. For two groups the equations force

```math
q_1=2q_0+c_0,\qquad q_0=2q_1+c_1,\qquad 3q_0=-2c_0-c_1.
```

Check divisibility and both intervals. For the central gap, a grouped solver and a direct calculation agree on the shortest accepting radius. [All 75 batches](../results/four_survey.json) include counts and checksums of the ordered single-run distances. Exhaustiveness uses these finite calculations and the mathematical reductions. The kernels verify the positive examples.

## 3. Check a seed

In base 109803 the starting word has two ends of 33,625 digits each and a middle of 306 digits. After four additions one zero and one digit 109802 have appeared on opposite sides of this middle. The same rule works after any number of rounds. For each phase the first mismatch stays in the fixed ends. With $z=b^k$, each phase and its reversal are polynomials in $z$ of degree at most two. Check the identities at $k=0,1,2$. For one run only two evaluations are needed.

The [compressed digit file](../results/four_residues.txt.xz) stores 14,524,342 digits losslessly. Split each line in two, read each half from the outside in, and initialize $x_0=0$ for each half. Decode the stored residual $r_i$ by $x_i=(r_i-2x_{i-1}-4)\bmod b$. Reverse the second decoded half and join them. The predictor only reduces the file size. The SHA-256 in each record covers the original decimal digit labels separated by commas, with no final newline.

[Lean](../formal/PackedRuns.lean) reduces the [packed arithmetic](packed-digits.md) to the existing polynomial checker. For growth one it checks two consecutive rounds so both repeated runs can grow by one. The [replay](../results/four_survey_lean.json) reads all 127 integers back out of 55 theorem exports and checks each export with Lean and Nanoda.

```sh
python3 -B -I scripts/four_survey.py --base 109803
python3 -B -I scripts/four_survey.py
python3 -B -I scripts/four_survey.py --lean --workers 3
```

To repeat the exhaustive search, build the native targets first.

```sh
xmake -b one_overflow_forward
xmake -b one_overflow_reverse
xmake -b four_equal
xmake -b audit_four_equal
xmake -b paired_short
xmake -b audit_paired_short
xmake -b return_search
python3 -B -I scripts/four_survey.py --search --cache build/four-cache
```
