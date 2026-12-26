# Period-independent termination from bounded initial core widths

**English** · [简体中文](normalized-core-termination.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

The normalized core map has no cycle containing a core of width at most
seven in base 14, or at most six in bases 20, 24, and 36. These exclusions
place **no restriction on the cycle period or on the widths of its other
members**. They follow by enumerating every possible cycle member in the
specified initial widths and following each actual orbit until a map-domain
failure, rather than merely testing a list of return periods.

The same computation classifies every normalized cycle meeting widths at
most seven in base two and at most six in base 26: it finds three and one
known two-core-step cycles respectively. No new cycle or Lychrel family is
claimed. The conclusion concerns the core map of the
[shell construction](long-core-returns.md), not arbitrary reverse-and-add
orbits. A failure of this partial map means that this core architecture
cannot continue; ordinary integer reverse-and-add itself remains defined.

## 2. The partial map and normalization

For a fixed-width word of length $\ell$, value $w$, and base $b\ge2$, let
$R_\ell$ reverse exactly $\ell$ digits, retaining leading zeros. Set

```math
z=w+bR_\ell(w)+b-1-b^\ell,
\qquad F_{b,\ell}(w)=z+1+R_{\ell+1}(z).
```

The map is defined only if both $z$ and its image lie in
$`[0,b^{\ell+1})`$. Padding adds an outer pair,

```math
E(W)=(b-1)W0.
```

Normalize a word by removing every available such pair. Write
$N(F(W))$ for the normalized image. The padding identity
$F(E(W))=E(F(W))$ holds **with equivalent definedness**; its proof is in
[long-core-returns.md](long-core-returns.md). Therefore normalization is
an exact quotient of the partial map and cannot hide a domain failure.

If one normalized step removes $a$ pairs, its width changes by $1-2a$.
On a cycle of $m$ core steps with $g$ removed pairs in total, summing
width changes gives

```math
0=m-2g,\qquad m=2g>0. \qquad\text{(1)}
```

Consequently every normalized cycle corresponds to an even number of
core maps and to an equation $F^{2g}(W)=E^g(W)$. Each core map represents
two ordinary reverse-and-add steps. Compatible outer words and
nonpalindromicity are additional requirements for a Lychrel certificate.

## 3. Enumerating every possible small cycle member

The [endpoint theorem](core-endpoint-dynamics.md) proves that every
normalized cycle member has last digit

```math
d\in D_b=\{\lceil b/2\rceil,\lceil\lceil b/2\rceil/2\rceil,
\ldots,1\}
```

and first digit $`h\in\{d-1,d\}`$. These words are already normalized
because $`d>0`$. A first digit of zero is allowed and must be retained.
The [period-independent checksum](core-period-congruences.md) gives

```math
w\equiv(-1)^\ell\pmod{b+1}. \qquad\text{(2)}
```

Width zero has only $w=0$, which cannot satisfy (2). At width one,
(2) requires $w=b$ modulo $b+1$, outside $`0\le w<b`$. Thus every cycle
member has width at least two.

For $\ell\ge2$, write the remaining middle digits as an integer $u$:

```math
w=h b^{\ell-1}+bu+d,\qquad 0\le u<b^{\ell-2}.
```

Put $s=(-1)^\ell$. Since $b\equiv-1\pmod{b+1}$,

```math
w\equiv-hs-u+d\pmod{b+1}.
```

Hence (2) is exactly

```math
\boxed{u\equiv d-(h+1)s\pmod{b+1}.} \qquad\text{(3)}
```

For each pair $(h,d)$ there is one finite arithmetic progression of
middle values. Different endpoint pairs are disjoint, and (3) enumerates
every word satisfying the necessary conditions exactly once. The
implementation uses these progressions directly, including the empty
middle word at width two.

The radius-dependent checksum modulo $b-1$ is deliberately not imposed:
this search does not fix a return radius. No candidate is discarded
because it fails to return after a chosen finite list of periods.

## 4. Why finite termination excludes every cycle period

Let $S$ contain every candidate from Section 3 in an initial-width range.
Follow the deterministic normalized partial map from every $W\in S$.
There are three logically different outcomes:

1. A required map is undefined. Then $W$ cannot lie on any cycle, since a
   periodic orbit has an indefinitely defined future.
2. An exact pair $(w,\ell)$ repeats. The segment between its first two
   occurrences is a cycle. Earlier states are only a preperiod and need
   not themselves be returning cores.
3. An explicit resource cap is reached before either event. This input
   remains unresolved and yields no exclusion.

Any cycle containing a member in the checked width range contains a
member of $S$, by Section 3. Its orbit cannot terminate; it must be one
of the exact cycles reached in outcome 2 unless a cap left its input
unresolved. If every input terminates, no such cycle exists. If every
input either terminates or reaches one of a listed set of cycles, that
list is complete for cycles meeting the checked widths. This is a
finite-domain, period-independent proof.

The argument does not require the orbit to remain in the initial-width
range. For example, a width-seven base-14 core takes 364 valid maps and
reaches width 371 before its next map fails. Rejecting that orbit when
it first leaves width seven would not prove termination. Likewise, a
128-step truncation would leave it unresolved. The saved run follows it
to the actual failure.

## 5. Complete saved computation

The search considered initial widths zero through seven, with a
1,000,000-candidate budget per base/width case. Every evaluated orbit had
a budget of 1,024 core maps and maximum visited width 2,048. No evaluated
orbit reached either cap. Width seven in bases 20, 24, 26, and 36 exceeded
the candidate budget and is explicitly unsearched.

| Base | Largest completed initial width | Candidates evaluated | Maximum valid steps before an outcome | Maximum visited width | Distinct cycles reached |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 7 | 42 | 10 | 9 | 3 |
| 14 | 7 | 308,913 | 364 | 371 | 0 |
| 20 | 6 | 80,213 | 114 | 120 | 0 |
| 24 | 6 | 138,493 | 128 | 134 | 0 |
| 26 | 6 | 176,033 | 272 | 277 | 1 |
| 36 | 6 | 560,320 | 116 | 121 | 0 |
| Total | | 1,264,014 | | | 4 |

There are 1,263,990 terminal failures and 24 inputs that reach one of the
four cycles. All terminal failures in this run have status
`image_outside_width`. At each one, the intermediate $z$ fits its width,
but $F(w)$ does not. The implementation also distinguishes an invalid
intermediate $z$, although that outcome did not occur in this dataset.

In particular, any normalized cycle in base 14 has minimum width at
least eight. Any normalized cycle in bases 20, 24, or 36 has minimum
width at least seven. These statements permit arbitrary later widths
and arbitrary periods; they do not exclude cycles whose every member
is larger than the checked bound.

### 5.1 The four exact cycles

The displayed digit lists run from most to least significant, including
leading zeros. Each row is a two-core-step cycle with one absorbed pair
per cycle, hence a four-step ordinary reverse-and-add core return.

| Base | First core | Second core |
| ---: | --- | --- |
| 2 | `[0,1]` | `[1,0,1]` |
| 2 | `[0,0,0,1]` | `[0,1,0,1,1]` |
| 2 | `[0,0,1,0,0,0,1]` | `[0,1,1,1,0,0,1,1]` |
| 26 | `[6,14,7]` | `[13,16,15,13]` |

These agree with the previously studied
[binary cores](binary-core-dynamics.md) and
[base-26 core language](base26-complete-core-language.md). The third
binary cycle visits width eight even though its minimum width is seven.
Some enumerated inputs enter a listed cycle only after a preperiod.
For example, a width-two input in base 26 enters the known width-three
cycle; this does not create a returning core of width two.

### 5.2 Long terminating examples

All initial values in this table are decimal integers whose core width
is separately specified. Leading zero digits remain part of the core.

| Base | Initial width | Initial value | Valid core steps before failure | Width at failure |
| ---: | ---: | ---: | ---: | ---: |
| 14 | 7 | 256439 | 364 | 371 |
| 20 | 6 | 2671621 | 114 | 120 |
| 24 | 6 | 7229401 | 128 | 134 |
| 26 | 5 | 405809 | 272 | 277 |
| 36 | 5 | 430309 | 116 | 121 |

The exact final values and depth histograms are retained in the summary
artifact. These examples explain why a long but finite surviving prefix
must not be presented as a new persistent structure.

## 6. Independent audit and artifacts

The generator uses the integer formula for $F$ and the middle progression
(3). The validator imports neither implementation. It checks candidate
completeness by scanning the entire progression (2) in each completed
width and independently testing the endpoints.

It then replays every trajectory by digit-column arithmetic in complement
coordinates. For $C=b^\ell-1-w$, the exact identities are

```math
T=C+bR_\ell(C)+1,\qquad
z=b^{\ell+1}-1-T,
```

```math
\overline{F(w)}=T+R_{\ell+1}(T)-b^{\ell+1}.
```

The first column addition must fit width $\ell+1$; the second must
overflow exactly once. Its leading one is removed, the remaining digits
are complemented, and padding is stripped. Thus the audit checks actual
failure conditions through a separate arithmetic representation, rather
than trusting a generator status or a digest alone.

The audit verifies 44 complete candidate sets, scanning 91,164,552
checksum-progression values. It independently performs 10,091,609 valid
digit-map steps, verifies all 1,263,990 terminal failures and 24 cycle
entries, and checks the eight edges of the four deduplicated cycles.
Four candidate-budget skips remain explicit. The source archive's hash
is recorded for identification; the full recomputation supplies the
evidence.

- [Search implementation](../lychrelf/normalized_core_search.py).
- [Summary and deepest examples](../results/normalized_core_termination.json).
- [Every input outcome](../results/normalized_core_termination.json.gz).
- [Independent audit record](../results/normalized_core_termination_validation.json).

The compressed archive stores one row per input as
`[initial_value, steps_completed, status_code, maximum_visited_width, cycle_id]`.
Its status dictionary distinguishes failures, exact cycles, and resource
limits. Exact cycles retain their digit widths and padding counts. The
summary omits the per-input rows but preserves counts and histograms.

```bash
python3 scripts/search_normalized_core_termination.py
python3 scripts/validate_normalized_core_termination.py
python3 -m unittest discover -s tests -p 'test_normalized_core_search.py' -v
```

The focused tests compare candidate sets with exhaustive small-width
enumeration, compare integer and complement-digit maps including domain
failures, recover a binary control, replay the long base-14 failure, and
check that resource caps remain unresolved. A repetition reached exactly
at the step cap is still recognized as a cycle.
