# Complete all-repetition classification of the controlled carry catalogue

Every one of the **245,322** templates in the frozen width-fifteen
carry-cycle catalogue is now classified for **every nonnegative
repetition count**. None can generate a different accepting base.

| Exact outcome | Templates |
| --- | ---: |
| The original base accepts at every repetition count | 369 |
| Only zero insertions accept, at the original base | 244953 |
| Unresolved | 0 |

This theorem has a precise scope: choose one simple directed carry
cycle, insert repetitions of that same cycle at one position of one
of the frozen accepting paths, and keep the original suffix. Different
cycles mixed in one excursion, nested insertions, new prefixes, and
unrestricted carry paths are not classified.

## 1. Combining the proofs without altering historical evidence

The [original catalogue proof](width15-carry-pumping.md) and its
[independent review](width15-carry-pumping-review.md) classified
245,307 templates by exact state loops, failed prefixes, and norm
bounds. Its 15 remaining templates had only a 32-repetition check.
That report remains frozen as the record of what was then proved.

The following new proofs form a disjoint partition of precisely those
15 previously unresolved templates:

| New proof | Templates | Saved algebra IDs |
| --- | ---: | --- |
| [Base 27026](base27026-self-loop.md) | 2 | 17 |
| [Base 51326](base51326-self-loop.md) | 1 | 24 |
| [Bases two and 1106](carry-pumping-remainder.md) | 12 | 6,7,8,10,11,12,13 |

Each proves that the retained center equation has an integer base only
at zero inserted loops. This necessary condition excludes all positive
insertions before the remaining digit inequalities need to be imposed.
Adding these 15 to the earlier 244,900 prefix failures and 38 norm
exclusions gives 244,953 zero-insertion-only templates. The remaining
369 have a complete numeric-state loop: at their original base one
legal traversal returns to the same state, so induction permits every
repetition. Fixed-carry-path rigidity excludes a second base for each
such repeated path. These two cases exhaust the catalogue.

## 2. The arithmetic mechanism that closes the last cases

Each of the last four normalized center equations has form
`C_n*b+D_n=0`, after multiplying by an explicitly nonzero rational
factor. Wronskian or dual quadratic-form identities restrict the odd
nonzero coefficient C_n to a finite set of signed divisors. Exact
modular periods eliminate every target except C_0. A further complete
period forces a possible return to C_0 into an index class n=h*k.

An exact integer matrix identity `T^h=I+pB`, with p odd, and a nonzero
projected derivative `ell*B*v mod p` then give

```text
v_p(ell*((I+pB)^k-I)*v) = 1+v_p(k), k>0.
```

The expression cannot vanish, so the original target also cannot recur
at a positive index. Both the direct binomial argument and the
prime-power induction proving this identity are written out in the
linked loop documents. A finite scan alone, or a period of one vector
without the required matrix identity, would not prove this step.

The two last conics were independently reconstructed during root
review from rational coefficient matrices and the dual quadratic form.
Their coefficient lists in `C^2,CD,D^2,CE,DE,E^2`, with E=4^n, are

```text
base 1106: [278,91,68,228864,645120,630194176]
base two:  [38,-29,8,1046400,-537600,8303411200].
```

Their respective target sets are `{1,601}` and `{-6335,-7,1,905}`.
The root separately recomputed the common cubic transfer's eighth
power, the derivative residues 11 and 8 modulo 17, and the complete
mod-17 and mod-19 target-index sets. These agree with the independently
written component validator. No conceptual or arithmetic defect was
found in the group equivalences, normalization factors, conic reductions,
or all-index lifting arguments. Within each of the two groups, the
saved forms are related by nonzero scalar factors, with their first
three terms and common exact operator identity establishing equality
for every n, not by fitting.

## 3. What the completion changes for further research

Repeating a single simple cycle inside this catalogue cannot produce
an infinite sequence of different accepting bases, or even one new
accepting base. A useful next experiment must change something outside
this proved scope: combine distinct cycles, change the carry backbone
or suffix, or use a different return architecture. The theorem does
not imply that every closed walk in the branching carry graph is a
power of one simple cycle. That would be false and is not assumed.

This result concerns a controlled family of constructions, not all
core widths in every base and not all Lychrel numbers. The separate
[dyadic sieve](dyadic-core-base-sieve.md) supplies unbounded-width base
progression exclusions with different quantifiers. Neither theorem
establishes a decimal Lychrel number.

## 4. Integrated evidence

```bash
python3 scripts/integrate_carry_pumping_catalogue.py
```

The integration script checks all 245,322 distinct historical template
identities, the original outcome counts, and the exact disjoint coverage
of all 15 unresolved records by the three new packages. It verifies the
full prefix, terminal loop, and parity of the single base-51326 template
against the frozen path. All component source bindings are rechecked.
The result binds every proof dependency by SHA-256 without rewriting
any predecessor report.

This is an inventory and dependency audit. The separate mathematical
validators reconstruct the carry equations, conics, closed modular
orbits, and lifting identities; their proof documents establish the
all-index conclusions. File hashes and status strings alone do not
prove those mathematical statements.
