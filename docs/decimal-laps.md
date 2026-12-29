# How many 53-step returns can the same decimal ends support?

**English** · [简体中文](decimal-laps.zh-CN.md) · [Topic index](topics.md)

**For three specific references, the answer is at most two, however long the middle is.** The bound applies even to the weaker requirement of recovering the sums of opposite digits. We obtain the exact answer at all 53 starting phases of each reference. Changing the phase can change the maximum from two rounds to none.

## 1. The starting data matter

Let $T$ be decimal reverse-and-add. Choose a reference $x_d$ below, a phase $0\le s<53$ and write $P,Q$ for the first and last $d$ digits of $T^s(x_d)$. We start from $P U Q$, where $U$ is **any finite digit word**, possibly empty. This is a new starting integer. It need not be on the orbit of the reference.

Index the opposite pairs from zero, starting at the ends. A run of $r$ returns requires the same outer $d$ sums as the starting value at **every** step $53,106,\ldots,53r$. The table gives the maximum over all $U$. It also gives the maximum if we allow arbitrary initial splittings of those sums, keeping a nonzero leading digit.

| Reference | No return | One round | Two rounds |
|---|---|---|---|
| [21,276](../results/decimal_21276.txt) | 1–52 | 0 | — |
| [50,036](../results/decimal_50036.txt) | 1–5 | 6–45 | 0, 46–52 |
| [55,143](../results/decimal_55143.txt) | — | 45–47 | 0–44, 48–52 |

All entries are **phase indices**. Requiring the original digits $P,Q$ changes just one entry. At depth 50,036 and phase 6 the maximum falls from one to zero. The [width classification](decimal-widths.md) also determines the answer at every middle length for phase zero of the last two references.

This rules out permanently repeating any of the 159 full profiles at those intervals. It leaves open returns at a smaller depth, after skipped rounds, or on other profiles. For example, the [55,143 reference](decimal-53-record.md) keeps **10,000** digits at each end for 4,785 consecutive rounds. There is no contradiction.

## 2. Why an arbitrarily long middle cannot help

**Fix a common outer cut.** If $n$ exterior sums are known, let $j<n$ be the deepest index with sum different from nine. That sum fixes the high carry sent outwards, independently of every deeper digit. The low stream is fixed from the units end. Hence the growth bit $\epsilon$ and the next $j+\epsilon$ exterior sums are determined. Apply this rule for one lap to the cyclically read reference rows, starting with $n=d$. The wrap is legitimate because each reference itself recovers its ends after 53 additions. Taking the minimum of all such $j$ gives a cut $w$ whose two carries are forced at every step.

**Retain joint possibilities.** The time layers are $0$ through $53$. A vertex stores the vector of sums built so far from cut $w$ inwards. An edge carries the current cut $(a,c)$. To add a column, choose a sum $q$ between 0 and 18 at each layer. At the first and last layers prescribe the required sum while the column index is below $d$. Connect consecutive choices only by a [valid digit step](decimal-panel.md) with factor $D=10^\epsilon$ and output digits $h,l$.

```math
q+10a=Dh+b,\qquad q+c=l+10e,\qquad q'=h+l,
\qquad -1\le b<D,\quad e\in\{0,1\}.
```

Label the resulting edge by $(b,e)$. Discard vertices not on any complete path. At depth $d$ each of the two time endpoints consists of a single identical vector. Concatenate as many copies as the proposed number of rounds. **Different laps may follow different paths.** Continue adding columns with no prescribed sums, even at the checkpoints.

**Use emptiness only.** After checking reachability in both directions, we may retain just a consecutive interval of layers and free its endpoints. Every true path still restricts to a path. The [certificate](../results/decimal_laps.txt) gives the successive intervals and the first extra column at which no path remains. A budget limit by itself gives no exclusion. These columns can cross the centre of a short word, since the equations are valid at every index below the whole width. No assumptions about how the middle evolves are needed.

## 3. Phase six and the last pair

For $d=50036$ and $s=6$, the starting pair at index 50,035 is $(6,2)$. Two last-step edges remain at depth 50,036. Their output pairs at that index are $(6,2)$ and $(7,1)$. Extending the whole time path by one more sum column eliminates the former. Every other pair agrees with the phase-six reference.

For example, use `99191400012` as the middle. The sums return but the last pair changes. Start instead with the output splitting at this pair. The first addition depends only on the sums, so the entire subsequent orbit is unchanged and now the digits also return.

## 4. Attainment at every sufficiently large width

The [102 witnesses](../results/decimal_laps_phases.txt) list depth, phase, rounds, extra radius and middle, in that order. To turn any one into infinitely many examples, trace the required depth backwards starting at $k=d$ at the last checkpoint. At each step find the first non-nine sum starting at index $k-\epsilon$ and replace $k$ by that index plus one. This provides the low digits, the high digits and the growth bit required at the next step. The depth never decreases.

If the final backward requirement is $d+n$, copy that many digits from each end of the witness. The copies may overlap **in the source**. Place them disjointly with any $a\ge0$ digits in between. This gives at least $10^a$ starts of width $2(d+n)+a$ attaining the bound. A mismatch within the protected ends excludes palindromes throughout the positive steps checked. The largest $n$ in the three groups is respectively **39, 83 and 86**. These are sufficient radii.

## 5. Independent checks

The [C++ search](../scripts/decimal_laps.cpp) propagates forwards first. The [Python verifier](../scripts/decimal_laps.py) starts backwards, represents vectors by base-19 integers and checks all examples by full decimal addition. CUDA helped locate witnesses. Neither the upper bounds nor their replay requires a GPU. The proof uses elementary carry equations. The [SAC and ATG calculation](decimal-synthetic.md) addresses a separate obstruction to matching boundary records.

```bash
xmake -b decimal_laps
python3 -I -B scripts/decimal_laps.py --native --all-phases
```
