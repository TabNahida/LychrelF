# A lift-irreducible core search over all bases through width 21

**English** · [简体中文](irreducible-palindromic-core-bases.zh-CN.md) · [Topic index](topics.md)

Among palindromic cores of widths at most 21, the exact two-core-map
return occurs in precisely these bases:

```math
\boxed{\{2,50,1286\}.}
```

This is an exact symbolic classification over all integer bases, with
no numerical base cutoff. The word width and the palindrome condition
are substantive restrictions. No new accepting base was found, and no
all-width classification follows from this experiment.

The search uses a structural consequence of the
[universal lifts](universal-core-lifts.md): every palindromic core is
irreducible under both nontrivial lifts. It therefore investigates a
class that those positive constructions cannot generate, rather than
enlarging their repetitions or simply widening the unrestricted search.
No novelty claim is made.

## 1. Why the universal lifts cannot produce palindromic cores

Both lift-A and lift-B words, including mixed block-symbol palindromes,
have the following features when at least one block is present:

- the word starts with the source core $W$, followed by digit zero;
- it ends with digit $b-1$, followed by the same source core $W$.

If the whole word were a palindrome, its outer $`|W|`$ digits would
first force $W$ to be a palindrome. The next inward pair would then
compare zero with $b-1$, which are unequal for $b\ge2$. This is a
contradiction. The same comparison also excludes ordinary shell padding
$(b-1)W0$ from being palindromic.

Thus palindromic cores lie outside all these nontrivial lifts. This
does not mean every irreducible core is palindromic. The separate
[lift-B normal form](core-lift-normal-form.md) provides a more general
base-preserving reduction, but its existence does not characterize the
remaining primitive words.

## 2. Palindromicity forces the last carry pair to swap

Use the exact folded state

```math
(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)
```

from the [symbolic base classifier](parametric-core-base-classification.md).
The next high core digit is

```math
\overline x=p-h_L+bh'_L+h'_R-bh_R. \qquad\text{(1)}
```

In a palindromic word it must equal the preceding low digit $p$.
Consequently

```math
b(h'_L-h_R)+(h'_R-h_L)=0.
```

The second parenthesis lies in $`\{-1,0,1\}`$, and $b\ge2$. Therefore

```math
\boxed{h'_L=h_R,\qquad h'_R=h_L.} \qquad\text{(2)}
```

Conversely, (2) makes (1) exactly $p$. Applying it at every folded
edge constructs equal mirrored digits throughout the word. Thus this
is an exact restriction, not a necessary-condition heuristic.

All initial states have $`(h_L,h_R)=(1,0)`$. Equation (2) makes the
pair alternate between $(1,0)$ and $(0,1)$ forever. Even-center
acceptance requires $`h'_L=h'_R`$, so it is impossible. Hence

```math
\boxed{\text{Every palindromic exact-return core has odd width.}}
```

The last carry pair is fixed at each step, leaving only six free carry
bits: 64 next-carry choices instead of 256. The remaining digit and
carry equations are unchanged and retain their exact arithmetic
progression/interval base domains.

The zero initial state $Z$ generates only maximum-digit/zero padding:
every outgoing edge has high digit $b-1$, while its preceding low digit
is zero. It therefore has no palindromic continuation. It also fails
its width-one center test. The restricted search starts at the other
three initial states. The earlier general theorem still excludes all
odd bases and bases divisible by four.

## 3. Exact search and a small existential pruning rule

Each state keeps its two rational affine digits, its carry bits, and
its exact base domain. The domain operations and one-base-per-accepting-
path theorem are those of the existing validated symbolic classifier.
The only new transition restriction is (2).

At folded depth $d$, the reconstructed palindrome is

```math
p_0p_1\cdots p_{d-1}p_dp_{d-1}\cdots p_1p_0,
```

with width $2d+1$. The usual odd-center test then decides acceptance.
Identical states and domains at a fixed depth can be merged, since
all future edges and center tests depend only on that pair. One retained
path is enough to establish the existence of a base at a width bound.

There is one additional safe pruning rule. Once a base is witnessed,
a finite state domain containing only already witnessed bases can be
discarded. Its descendants cannot introduce a new base. Since processing
is by increasing width, the first witness still records the minimum
palindromic core width. Only two states were removed this way in the
reported run; the saving comes primarily from the palindrome restriction.

The complete layer counts are:

| Core width | Symbolic states | Legal inward edges | Covered finite domains removed |
| ---: | ---: | ---: | ---: |
| 1 | 3 | 21 | 0 |
| 3 | 21 | 50 | 1 |
| 5 | 50 | 97 | 0 |
| 7 | 97 | 192 | 1 |
| 9 | 192 | 384 | 0 |
| 11 | 384 | 768 | 0 |
| 13 | 768 | 1,536 | 0 |
| 15 | 1,536 | 3,074 | 0 |
| 17 | 3,074 | 6,144 | 0 |
| 19 | 6,144 | 12,288 | 0 |
| 21 | 12,288 | Not needed | 0 |

The run processes 24,557 state/layer pairs and 24,554 legal edges.
It extends the unrestricted width-eleven baseline only within this
proved irreducible subclass. It does not enumerate all cores through
width 21.

## 4. Witnesses, limits, and the unsuccessful discovery branch

The three minimum-width witnesses are:

| Base | Minimum palindromic core width | Core digits |
| ---: | ---: | --- |
| 2 | 3 | `[1,0,1]` |
| 50 | 7 | `[13,2,20,12,20,2,13]` |
| 1286 | 7 | `[322,722,20,528,20,722,322]` |

Each is checked directly in the original fixed-width core equations,
independently of the restricted carry path that found it. All three
were already present in the width-eleven artifact. The source paths,
affine states, and accepting singleton domains are saved in the new
result record.

The working hypothesis was that removing lift-generated cores and
forcing equal mirrored digits might expose a new accepting base at a
larger width with a small search. That discovery did not occur through
width 21. The result does not prove that these are the only bases with
palindromic exact-return cores at arbitrary widths. It also leaves
nonpalindromic primitive cores unexamined beyond the earlier bound.

A new returning core would still need its separate outer-shell criterion
before implying a Lychrel family. No new core base or Lychrel base is
claimed here. The base-1286 witness has its already independent
[full shell certificate](base1286-shell-family.md).

## 5. Independent checks and reproduction

The [search script](../scripts/classify_palindromic_core_bases.py) writes
[palindromic_core_bases_width21.json](../results/palindromic_core_bases_width21.json).
The [validator](../scripts/validate_palindromic_core_bases.py) uses the
separate numeric carry solver and filters it by the actual digit equality
$\overline x=p$, rather than assuming the symbolic swap rule. It checks:

- numeric restricted paths through width 21 in 103 selected bases
  (2 through 100, together with 146, 482, 1286, and 34706);
- 894 state/layer cases and 1,391 numeric edges before filtering;
- every palindromic word of widths one through seven in bases two
  through eight: 11,837 direct integer checks and 49 exact count
  comparisons with the numeric folded automaton.

All agree with the symbolic result. The numeric controls include bases
that have known nonpalindromic cores, ensuring the new restriction is
actually applied. The [validation record](../results/palindromic_core_base_validation.json)
retains the accepted counts at each sampled width and base.

```bash
python3 scripts/classify_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_bases.py
```

The finite numeric checks audit the implementation. The no-base-cutoff
claim comes from the exact symbolic domains, the justified finite-domain
pruning, and the exhaustive 64-choice carry enumeration at every retained
state through the stated width.
