# LychrelF — Find Lychrel Number

**English** · [简体中文](README.zh-CN.md)

**Tab Ye · Preliminary research results**

In which bases can an integer avoid palindromes forever under repeated
reverse-and-add? LychrelF finds such integers, proves why they work, and
studies what still prevents a proof in decimal. **The case of 196 in
base 10 remains open.**

[**Browse all 222 indexed bases**](docs/bases.md) · [Results and proofs](docs/results.md) · [Reproduce the checks](docs/verified/README.md) · [Research guide](docs/README.md) · [Topic index](docs/topics.md)

## A Lychrel number in base 3

**★ Tab Ye** found this 63-digit ternary seed in LychrelF.
Its value $s$ in decimal is **381698223879930462812214215217**.

```text
100000010001120000000000100002202221112100220121122200120120100
```

Let $R_b(n)$ be the integer obtained by reversing the digits of $n$ in
base $b$ without padding.
One addition gives $T_b(n)=n+R_b(n)$. Start with the [86-digit word](docs/ternary-lychrel.md#1-a-short-proof-from-one-ternary-string)
$W(0)$. To form $W(k)$, insert $k$ zeros after the first seven digits and
$k$ twos before the last seven. The seed reaches $W(5)$ after 55 additions.
Every further 20 additions insert six more zeros and six more twos.

```math
T_3^{55}(s)=W(5),\qquad T_3^{20}(W(k))=W(k+6)\quad(k\ge 0).
```

The first 55 steps avoid palindromes. In each of the 20 repeating phases,
a fixed pair of opposite digits disagrees for **every** $k$. That mismatch
is what turns the observed pattern into a proof. The seed is the least
palindrome-free ancestor of $W(5)$. This leaves the global minimum open.

[Elementary proof and short Python check](docs/ternary-lychrel.md) · [Lean statement](docs/verified/catalogue/Seeds11.lean#L32) · [Ancestor calculation](docs/ordinary-ancestry.md)

## Which bases have examples?

**★** marks constructions and results found by **Tab Ye in LychrelF**.
The mark applies to the stated result. Several bases already had other
examples, as detailed in the [comparison with earlier work](docs/bases.md#earlier-work).
The project makes no claim of worldwide priority.

| Base | What LychrelF establishes |
|---|---|
| **3** | ★ The seed above and [infinitely many pairwise disjoint trajectories](docs/ternary-lychrel.md#3-arbitrary-codes-and-distinct-forward-trajectories). |
| **6** | ★ [Two families indexed by finite words](docs/base6-orbits.md). Codes with a nonzero symbol give infinitely many disjoint trajectories beyond the six previously described. |
| **13** | ★ [Four two-parameter families](docs/base13-one-run.md) and a classification at the shortest period, 10, for one growing run of a repeated digit. Existence in this base was known. |
| **197** | ★ [Binary codes](docs/base197-one-run.md) give $2^m$ disjoint trajectories starting at length $378+470m$ for every $m\ge0$. Six additions grow the middle by three digits. |
| **2076, 3921, 4501, 9213** and others | ★ The [one-run catalogue](docs/ordinary-one-run-families.md) covers **200 bases** including 4, 13 and 197. Among bases up to one billion, [exactly 148](docs/lifted-one-overflow.md) admit a three-step return of this type. The smallest is 3921. |
| **950, 1010, 1106, 1286, 1502, 1538, 1634, 2906, 27026, 4073906** | ★ [Four-step constructions](docs/bases.md#four-step-constructions) with explicit seeds. The [base-4073906 seed](docs/base4073906-shell-family.md) has **1,583,958 digits**. |
| **Every power of two** | For $b=2^m$ with $m\ge 1$, the [five-digit seed](docs/power-entrance.md) $b^4+b^3-2$ works. LychrelF proves its exact length growth and counts all ancestors of its second iterate. |
| **2, 4, 8, 9, 11, 16, 17, 26, 50, 98, 146** | [Reference examples](docs/reference-proofs.md), [paired returns](docs/paired-periods.md) and [four-step families](docs/extended-base-shell-families.md) in bases with earlier constructions. ★ In base 146, an [asymmetric construction](docs/base146-context-shell-families.md) gives a further two-parameter family. |

The [index](docs/bases.md) counts each base once. Lean and Nanoda checked
one explicit seed in **209 bases**, including **72 odd bases**. Word identities
and computational certificates cover **13 additional bases**. The
power-of-two theorem continues beyond this finite list. [Other work](docs/bases.md#earlier-work)
also reports examples in **20, 77, 235, 306, 390 and 467**, outside the index.

[VanLandingham's convention](docs/positive-steps.md) tests after the first
addition. The strict convention also tests the starting number. Every indexed
seed passes both. In base four, $255=3333_4$ is the least positive-time
example. The strict minimum is **290 or 318**. The [4,194,304-step check](docs/verified/appendix-290/README.md)
of 290 leaves that question open.

Two results connect these examples across bases. A [one-step palindrome
test](docs/verified/appendix-hit/README.md) formalizes the known rule for
bases three and above and handles the binary exception. The
[inverse-orbit classification](docs/results.md#the-full-inverse-orbit-of-a-seven-digit-target)
finds every positive integer reaching a specific seven-digit target.
In decimal the target is **1,098,900**. All 921 inputs that reach it,
including the target itself, produce a palindrome within 13 additions.

## What can be proved in decimal?

Keep adding after each palindrome. For every positive input, the earliest
possible times of the first twelve visits are known, together with
[all inputs attaining each minimum](docs/verified/appendix-middle/README.md).

| Visit | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | **12** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count from step 1 | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 11 | 12 | 16 | 18 | **53** |
| Include step 0 | 0 | 1 | 2 | 3 | 5 | 7 | 9 | 10 | 11 | 15 | 17 | **52** |

- **Twelfth visit.** The [exact criterion](docs/verified/appendix-exact/README.md) is especially simple. The first output, or the input when step zero counts, must be a palindrome made of copies of `10001` separated by 19 or at least 21 zeros. A gap of 20 fails. A single copy works, as in `10000 → 10001`.
- **Frequency.** If $H(n,t)$ counts palindromes in the first $t$ outputs, then $7H(n,t)\le t+59$. Including the initial value changes 59 to 60. [Both constants are sharp](docs/verified/appendix-seventh/README.md). The [bounds for 196](docs/verified/appendix-orbit/README.md) still allow a future first visit.
- **Search limits.** A return with fixed ends around one growing constant run needs [at least 52 steps in decimal and 56 in base six](docs/verified/appendix-frontier/README.md). Other kinds of trajectories remain possible.
- **Arithmetic tensor geometry (ATG).** For the twelfth-visit test on 256 digits, the usual middle cut has matrix rank 120,828 when counting from step one. [Reading opposite digits together](docs/verified/appendix-paired/README.md) bounds every cut rank by 28 at every width.

## Check the results

From the repository root with Python 3.11 or later, verify the ternary family,
print the selected seed and check all 231 witnesses in the finite catalogue.

```sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/ordinary_catalog.py --base 3
python3 -B scripts/ordinary_catalog.py
```

Build the [C++20 search programs](docs/native-search.md) with
[xmake](xmake.lua), GCC, OpenMP and GMP. Python schedules the experiments
and checks the arithmetic independently. To reproduce the scanner tests, run

~~~sh
xmake -j4
xmake test
python3 -B scripts/replay_ordinary.py --bin-dir build/native --groups scan
~~~

The [verification guide](docs/verified/README.md) covers **562 named results**
checked by Lean and Nanoda, the 209 separate seed statements and the
computations outside those proofs.

## Citation and scope

**Tab Ye.** *LychrelF — Find Lychrel Number*. Preliminary research,
December 2026. [Archived proof revision](https://archive.softwareheritage.org/swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/) · [Archive record](docs/submission-status.md) · [License](LICENSE)

OpenAI Codex assisted with the mathematics, software, formal proofs,
verification and writing. These results have not been peer reviewed.
