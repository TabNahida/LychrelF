# Exact classification of affine run-length families

**English** · [简体中文](family-classification.zh-CN.md) · [Topic index](topics.md)

Seed counts can greatly exceed the number of structures represented by
their eventual trajectories. `lychrelf.families.classify_scan` groups
certified templates only when it proves exact equality under phase rotation
and an integer parameter shift. It does not group by matching a sampled
integer, a string hash, a list of growth rates, or a similar-looking plot.

## Objects and scope

A family in base $b$ has a fixed period $p$. Phase $j$, at integer
parameter $m\ge0$, is the canonical most-first run word

```math
F_j(m)=d_{j,1}^{u_{j,1}+v_{j,1}m}\cdots
       d_{j,r_j}^{u_{j,r_j}+v_{j,r_j}m}.
```

The conditions are $u_{j,i}\ge1$, $v_{j,i}\ge0$, distinct adjacent
digits, and a nonzero leading digit. At least one run grows. Canonical RLE
is unique, and positivity ensures that its run structure never changes
for $m\ge0$. The exact certificate proves all phase transitions,
including $`F_{p-1}(m)\to F_0(m+1)`$, and excludes every palindrome.

The classifier only considers rows marked `proved_by_symbolic_family` in
the input scan's `proved` list. It then **recomputes** the symbolic proof
and the seed's finite entry path; saved status strings and saved certificate
booleans are not accepted as substitutes. Failed claims are listed in
`rejected`, and no input dictionary is changed.

## Exact equivalence and its witness

Let $F$ be a reference family and $G$ a candidate family. They must
have the same base and the same period $p$. A witness consists of

- a rotation $`0\le r<p`$;
- an integer parameter shift $k$, which may be negative.

For candidate phase $j$, set

```math
i=(j+r)\bmod p,\qquad w_j=\left\lfloor\frac{j+r}{p}\right\rfloor.
```

The identity to be proved is

```math
G_j(m)=F_i(m+k+w_j).
```

Every phase is compared exactly. The ordered run-digit lists and growth
vectors must agree, and every initial run length must satisfy

```math
u^G_{j,a}=u^F_{i,a}+(k+w_j)v^F_{i,a}.
```

For a zero slope, this requires the two initial lengths to be equal.
For a positive slope, it yields an integer value

```math
k=\frac{u^G_{j,a}-u^F_{i,a}-w_jv^F_{i,a}}{v^F_{i,a}}.
```

Every positive-slope run must yield the **same integer** $k$. One
different constant, one nondivisible difference, or one inconsistent value
rejects that rotation. The algorithm tries all $p$ rotations. A match
therefore proves an identity of complete canonical digit words for all
allowed parameters; no finite sampling is used in this comparison.

### Why the cycle boundary matters

Starting a four-phase family at phase 3 produces the order

```text
F_3(m+k), F_0(m+k+1), F_1(m+k+1), F_2(m+k+1).
```

Simply permuting the four phase records loses the parameter increment in
the last three records and can falsely identify different words. The
`floor((j+r)/p)` term accounts for precisely those boundary crossings.

### Domain and interpretation

The witness is valid for every integer

```math
m\ge\max(0,-k).
```

This keeps both families inside their certified nonnegative domains.
Consequently the result is equality of **eventual tails**, not equality
of the two original seeds or of their finite prefixes. In terms of the
flattened phase index, the time shift is the single integer $pk+r$.

The returned witness includes `rotation`, `parameter_shift`,
`iteration_shift`, `candidate_parameter_min`, and every phase's reference
index and parameter offset. Members also retain their decimal seed and
entry step, so a reader can connect the template identity to both exact
seed trajectories.

The relation is symmetric on eventual tails: invert the integer time
translation and choose its residue modulo $p$. It is transitive because
time translations add. Thus comparing each candidate with an existing
representative gives valid equivalence classes within this restricted
relation. The representative is chosen deterministically from the supplied
report; labels such as `base2-family1` are local labels, not universal
names for mathematical families.

## What this classification does not establish

- Different periods remain separate, even if one is a multiple of another.
  For example, concatenating two cycles and doubling all slopes describes
  the same orbit with a different parameter scale, but this implementation
  intentionally does not identify the two representations.
- General reparameterizations $m\mapsto am+c$, residue subfamilies, and
  embeddings across different bases are not included.
- General repeated multi-digit blocks, multiple independent parameters,
  and non-affine growth are outside the template class.
- A separate group is not by itself a claim of disjoint orbits, a new
  construction, a smallest seed, or an exhaustive classification of that
  base. Failure to group is conservative; unsupported identifications
  are avoided at the cost of possible extra groups.
- This classifies the accepted rows of one finite search. It does not
  classify all integers or all possible nonpalindromic trajectories.

## Reproducing the classification

Run from the repository root:

```python
import json
from pathlib import Path
from lychrelf.families import classify_scan

source = Path("results/multibase_1_1024_steps300.json")
classification = classify_scan(json.loads(source.read_text()))
print(json.dumps(classification, indent=2))
```

The API also accepts a single-base scan dictionary. Its result includes
groups, full representative templates, seed membership, exact witnesses,
recertification failures, and the explicit limitations above.

For the stored scan of decimal seeds 1 through 1024 in bases 2 through 16,
all 375 claimed proved rows pass recertification. They form the following
six groups under the stated equivalence:

| Base | Representative seed | Period | Number of seeds |
| --- | --- | --- | --- |
| 2 | 22 | 4 | 252 |
| 2 | 77 | 4 | 67 |
| 2 | 442 | 4 | 8 |
| 2 | 537 | 4 | 10 |
| 2 | 775 | 4 | 2 |
| 4 | 318 | 6 | 36 |

In particular, the binary seeds 22 and 77 have different complete canonical
phase templates and do not have a rotation-and-shift witness. The common
period four alone is insufficient to merge them. No group is assigned to
unresolved finite-search candidates.

## Verification coverage

The tests exercise positive and negative shifts, rotations crossing a cycle
boundary, exact materialization of witness identities, rejection of altered
fixed run lengths, forged saved status, a wrong seed entry, and an incorrect
phase count. They also cover the intentional separation of a doubled-period
representation and the distinct templates obtained from seeds 22 and 77.
The implementation uses exact integer comparisons and reruns the existing
exact symbolic verifier; it does not provide a separate formal proof kernel.
