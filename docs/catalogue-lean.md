# Machine-checked examples in 209 bases

**English** · [简体中文](catalogue-lean.zh-CN.md) · [Topic index](topics.md)

[Browse by base](bases.md#kernel-checked-seeds) · [Other constructions](bases.md#four-step-constructions) · [Verification guide](verified/README.md)

The [index](../results/ordinary_catalog.json) selects one ordinary
Lychrel number in each of 209 distinct integer bases, including 72
odd bases. These are positive integers whose reverse-and-add
trajectories avoid palindromes from time zero onward.
[`VanLandingham.of_strict`](positive-steps.md) transfers every result
to the convention testing steps one and later. The table gives
the origin of the selected seed in each base.

| Selection | Bases | Lean encoding |
| --- | ---: | --- |
| One growing constant run | 200 | Two identical runs, repeating the period twice if needed |
| Paired runs with a fixed center | 6 | Bases 3, 6, 8, 9, 11 and 16 |
| Earlier affine examples | 3 | Bases 2, 17 and 26 |

The [kernel report](../results/catalogue_lean.json) covers precisely
these 209 starts. The Python index additionally checks overlapping
examples, for 231 witnesses in all. The selected starts contain
502,329 digits. The longest is 91,374 digits in base 59,576.
No completeness, discovery priority or global minimum is claimed.
Base ten is absent. The separate [power-of-two proof](power-entrance.md)
covers infinitely many bases with one formula.

## Where to look

* For base three the selected integer is
  **381698223879930462812214215217**, written in decimal. After 55
  additions it enters a family with 20 phases and 12 digits of
  growth per return. The [arithmetic interface](formal-suite.md)
  includes a separate proof for the same seed, disjoint orbits
  and quantitative bounds in bases three and six.
* In a checkout, use [the digit table](verified/catalogue/starts.tsv).
  The proof archive has the same file at `catalogue/starts.tsv`. Each line starts
  with the base in decimal and a tab, followed by decimal digits
  separated by commas, most significant first. Its [reader](../scripts/catalogue_digits.py)
  checks every seed against the index. For example, run
  `python3 -B scripts/catalogue_digits.py docs/verified/catalogue/starts.tsv --base 3`
  from the repository root.
* In the full research tree, `python3 -B scripts/ordinary_catalog.py --base 3`
  checks the original witnesses and prints the selected digits.
  `python3 -B scripts/catalogue_digits.py build/release/catalogue/starts.tsv --make`
  generates the full text file.

## Why the checker suffices

Write a phase as $`X\,r^k\,Z\,s^k\,Y`$, where exponents here denote
digit repetitions. The end words have the same positive width $w$.
The fixed middle has width $l$ and can be empty. Allow leading zeros
in the encoded middle and suffix. Keep all these widths in the
certificate. A nonzero leading digit and $X\ne\mathrm{rev}_w(Y)$
guarantee canonicity and a mismatch at every parameter $k\ge0$.

Put $u=b^k-1$, $B=b^w$, $C=b^l$, $v=(b-1)(XC+Z)$ and
$h=((b-1)X+r)C$, now using integer values of the fixed words.
Multiplying the value of the phase by $b-1$ gives
```math
vB+(b-1)Y+(v+h+s)Bu+hBu^2 .
```
Exchanging the runs and reversing the fixed words gives the same
formula for the reversed value. Splitting a block into halves
recursively reverses it at a prescribed width. Padding to a power
of two and then removing the padding also works for an all-zero
block. The [Lean module](../formal/RunCertificate.lean) proves
these facts and relates the result to ordinary division and remainder.

Add the two coefficient triples and compare to the next phase.
On a closing edge increasing $k$ by $a$, substitute
$u\mapsto b^a u+(b^a-1)$. The identity therefore holds for
every $k$, including zero. The theorem `RunCertificate.traverse`
propagates the true integer additions and each mismatch through a full
period. `RunCertificate.checked` iterates this argument indefinitely.
`RunCertificate.prior` adds a finite initial step with its own
nonpalindrome and sum checks. In a one-run example growing by an
odd number of digits per period, the two identical insertions can
represent the even increase after two periods.

The final theorem in base $b$ has name `Catalogue.base` followed by
the decimal base and conclusion `Coded.Lychrel (b := b) (by decide) n`
with the concrete integer $n$. The [literal reader](../formal/HexLiteral.lean)
turns large numbers into Lean natural number literals. The exported
proofs have no dependency on the literal reader. An independent
[Python check](../scripts/verify_catalogue_export.py) reads the exported
application tree, checks the predicate and both numbers, recovers
every digit by division and compares the canonical length and SHA-256
of the comma-separated digits with the index. This protects against
proving a true statement about the wrong input.

## Replay

Use Python 3.10 or later and the installed elan toolchain
`leanprover/lean4:v4.35.0` with `leanchecker`, `leanexport` and
`nanoda_bin` 0.4.19. No Mathlib or native evaluation oracle is
needed. From the proof archive root the following checks operate
on existing exports, then rebuild them from the generated sources.

~~~sh
python3 -I -B scripts/verify_catalogue_export.py --saved catalogue
python3 -I -B scripts/verify_catalogue_export.py --rebuild catalogue
~~~

From the full source archive or working tree one can also regenerate
all batches from the underlying arithmetic data.

~~~sh
python3 -I -B scripts/verify_catalogue_export.py --keep build/release/catalogue
~~~

Each mode compares with the same report. Each batch is checked by Lean
and Nanoda with only `propext`, `Classical.choice` and `Quot.sound`
allowed. In each of 12 temporary negative controls the proof of one
seed is replaced by a sort. Both checkers must reject it. The batches
share dependencies, so summing declaration counts overcounts shared
lemmas. Use the default one worker to reduce memory use. With sufficient
memory, `--workers 3` processes independent batches concurrently.

## Provenance

Earlier constructions include
[Brockhaus on binary 22](https://oeis.org/A058042/a058042.txt),
[David Seal's examples](https://www.mathpages.com/home/dseal.htm),
[base-six families](https://doi.org/10.5281/zenodo.24706997)
and [self-similar cycle software](https://doi.org/10.5281/zenodo.25300068).
The two unmodified base-six families with no nonzero code symbols
meet the earlier base-six trajectories. The disjoint-orbit result
uses arbitrary finite codes, including nonzero symbols. The full
source package contains the comparison in `docs/release-evidence.md`.
The formal checks address mathematical validity of the named results.
They cannot certify authorship, novelty or peer review.
