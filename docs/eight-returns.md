# Which bases through 8191 admit an eight-step return?

**English** · [简体中文](eight-returns.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Exactly **65** bases from 2 through 8191 admit an eight-step return. Fifty already work in [four steps](four-survey.md), so their families can simply take two rounds. The following **15** have minimum eight. The four odd bases are **1045, 2313, 2889 and 4501**.

```math
8,20,114,126,242,426,802,834,1045,1794,2313,2889,3702,4501,5954.
```

A return in base $b$ means that ordinary reverse-and-add $T_b$ satisfies the identity below for all sufficiently large $k$. The $X_i$ are fixed words, the $U_i$ are nonempty words and $m,h$ are positive. The numeral has no leading zero. No restriction is placed on fixed lengths or on the number of words. We count the actual steps $p$, including multiples of a shorter return.

```math
W(k)=X_0 U_1^k X_1\cdots U_m^k X_m,\qquad
T_b^p(W(k))=W(k+h).
```

Combining the [earlier classification](center-powers.md) with these exclusions gives the full distribution of least lengths through eight. The [table of witnesses](../results/eight_returns.json) identifies each direct eight-step construction by its source file and digit checksum. All positive cases have strict Lychrel examples. The exclusions allow palindromes and apply only to this form of return.

| Least $p$ | 3 | 4 | 6 | 7 | 8 | Total |
|---|---:|---:|---:|---:|---:|---:|
| Bases | 1 | 50 | 8 | 1 | 15 | **75** |
| Odd bases | 1 | 8 | 4 | 1 | 4 | **18** |

## 1. Start from the outside

Restrict $k$ to a progression of stride $h$ to take $h=1$. The width gain $g=\sum |U_i|$ counts overflows. For $b\ge17$ the [endpoint bound](universal-exterior-growth.md) gives $1\le g\le4$. The binary overflow schedules give 22 patterns up to cyclic rotation. A phase change is allowed since each fixed number of additions preserves the growing strips away from bounded margins. For $b<17$ use the [small-base table](word-exterior.md), the positive cases in bases 2 and 8, and the ten additional graphs for bases 4 and 11 in the report. These last graphs have 541 reachable vertices and no cycle.

Set the alternating schedule `01010101` aside. In the [exterior graph](word-exterior.md), a periodic strip must produce a closed walk of primitive length dividing $g$ or $\mathrm{lcm}(a,z)$ for positive outer widths $a+z\le g$. All such lengths are at most $g$. The search can therefore stop as soon as it rules out simple cycles of length at most $g$ in the whole reachable graph. This settles 169,186 graphs.

For $g=1,2$ an alternative is to work backwards from [constant runs](paired-short.md). Period two collapses under an overflow. Equal constant digits reduce to the one-run test. Complementary extremes require checking the 256 possible carry words for $g=2$. Whenever the exterior reaches such a word, close the remaining gap in both parities. Exactly 153 exterior hits require this check.

### A three-digit exception in base 3217

Only `00010101` in base 3217 needs a separate test at $g=3$. Put $n=b-1$ and $M=\gcd(n,255)$. Subtracting the digit-sum congruences at adjacent $k$ gives $n\mid255D$ for the inserted digit sum $D$. Substitution gives $M\mid D$. With several blocks, [the middle digit argument](six-returns.md) leaves $D=n+d$ with $0<d<n$ in the complementary case. Here $M=3$ and $n/M=1072$ are coprime, so there is no such $d$.

For a single triple, try each reflection axis. If the digit on the axis is $a$, the three sums are $2a,D-a,D-a$. Propagate cyclic carries and rotate the axis on overflows. The nonconstant candidates have $(D,a)=(3216,292)$ or $(6432,2924)$ at the starting phase. Searching outwards from the targets takes 86 records and reaches no first pair.

## 2. The alternating schedule

* **One word.** A repeated digit $d$ requires $n\mid255d$ and $M\mid4d$. For a nonconstant word, choose a phase before an ordinary step and align reflection at residue 3. Try $(a,D-a,D-a,a)$ with $n\mid255D$ and $M\mid D$. Keep only [closed four-digit profiles](quad-spectrum.md). Across the 8,112 bases there are 3,954 constant and 12,736 nonconstant targets before symmetry reduction.
* **Several words.** Unequal outer widths one and three cannot support a nonconstant triple by [coprimality](coprime-overlap.md). Otherwise the outer periods divide two and [collapse](periodic-bulk-dynamics.md). Equal digits reduce to the first case. Complementary extremes give 38 carry words up to rotation by two and simultaneous complementation.

For each complementary case either disprove exterior reachability or rule out the entire interior. At a possible separator of depth $k+O(1)$, transfer one of the four high overflows to the low side. In those coordinates the first and last phases align. Remove the single neutral loop and unfold every departure, following the [separator argument](word-exterior.md). Exhaustion forces the strip to persist to depth $2k-O(1)$. Two groups of four steps then test the central gap at both parities. There are 306,063 interior exclusions and 2,193 by exterior reachability, accounting for all $8112\cdot38$ cases.

## 3. How to check the computation

The [C++ program](../scripts/eight_returns.cpp) runs two implementations of the column constraints, `interval` and `packed`. They share the case split and graph algorithms. Equivalent transitions can be represented with different multiplicities. The [per-base rows](../results/eight_returns.txt) retain both work counts where these can differ. The [Python checker](../scripts/eight_returns.py) requires matching classifications, full base coverage and zero pending cases. The negative census is a computation supported by the reductions above. The Lean proofs cover the individual positive examples.

The largest reverse searches visit 3,377,586,545 and 3,211,400,129 representatives in bases 7176 and 7326. The search stores exact keys. Above base 4094 it ranks the symmetry classes of the carry bits before encoding the four remaining offsets. A resource limit leaves a case unresolved until a different test finishes it. The first command checks the saved counts. The last command recomputes both passes and can require tens of GiB of memory. Use `--cache` for complete batches or set `LYCHRELF_CHECKPOINTS` to a private scratch directory to resume the largest individual traversals.

```sh
python3 -B -I scripts/eight_returns.py
xmake -b eight_returns
python3 -B -I scripts/eight_returns.py --search
```
