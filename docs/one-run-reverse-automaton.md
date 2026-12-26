# Reverse carry exploration and a digit-sum growth obstruction

**English** · [简体中文](one-run-reverse-automaton.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

Every one-constant-run return of period twelve in base six is excluded,
at every finite boundary width. The proof combines an elementary modular
condition with complete finite carry graphs. The modular condition closes
the two alternating overflow patterns left unresolved by the earlier
forward exploration.

Together with the previously certified exclusions at periods four and
eight and the bulk-digit period condition, this gives the following
necessary conditions for a base-six one-constant-run boundary cycle:

```math
\boxed{p\ge16,\qquad 4\mid p,\qquad 5\mid g,}
```

where $p$ is its period and $g$ is its total digit growth per period.
No assertion about the existence of a period-sixteen cycle follows.
The subsequent [endpoint-potential proof](exterior-growth-bounds.md)
excludes period sixteen and raises the combined lower bound to twenty.
The result concerns fixed finite boundaries surrounding one growing run;
it does not exclude general base-six Lychrel trajectories or structures
with more than one growing block. Extreme bulk digits are separately
excluded by the constant-drift argument in
[one-run-boundary-dynamics.md](one-run-boundary-dynamics.md).

## 2. The reverse-graph route

The remaining period-twelve patterns were

```text
010101010101
101010101010
```

with input bulk digits $(1,2,4,3)^3$. Although the two bit words are
rotations, their alignment with the specified bulk digits differs, so
both joint patterns must be considered.

The [forward carry construction](one-run-period-automaton.md) uses, at
radial depth $j$ and phase $i$, low and high digits $`x_i,y_i`$, incoming
low carry $c_i$, and outgoing high carry $h_i$. A prime denotes the next
radial state. Its exact equations are

```math
x_{i+1}=x_i+y_i+c_i-bc'_i,\qquad
O_i=x_i+y_i+h'_i-bh_i. \qquad\text{(1)}
```

If overflow bit $\delta_i=0$, then $`O_i=y_{i+1}`$ at the same radial
depth. If $\delta_i=1$, $O_i$ is the buffered high digit of phase $i+1$
in the target state. Indices are cyclic modulo $p$.

### 2.1 Complete predecessor enumeration

Rotate the phases so $\delta_{p-1}=1$. Given a target state, its carries
$`c'_i,h'_i`$ and its new buffers are known. Work backwards from phase
$p-1$ and choose $x_0$ first. At any phase, the following low digit
$x_{i+1}$ is already known. The high output $O_i$ is either a known
target buffer or the already chosen $y_{i+1}$. For each $`h_i\in\{0,1\}`$,
set

```math
s_i=O_i-h'_i+bh_i,\qquad
c_i=x_{i+1}-s_i+bc'_i. \qquad\text{(2)}
```

Retain only $`c_i\in\{0,1\}`$. Choose a digit $x_i$ and set
$`y_i=s_i-x_i`$, retaining the pair exactly when both digits lie in
$`[0,b-1]`$. At phase zero require $x_i$ to be the chosen $x_0$.
The predecessor buffers are the derived $y_i$ at phases immediately
following an overflow.

Every retained assignment satisfies (1), and every solution of (1)
occurs among these choices. Thus this procedure enumerates all labelled
predecessor edges, with no boundary-width cutoff. For the first radial
layer only, impose $y_i\ge1$ to ensure canonical leading digits.

### 2.2 A complete backward obstruction

Start the backward graph at the stable bulk state

```math
B=(e,e,(d_i)_{i\text{ after an overflow}}),\qquad
e_i=\left\lfloor\frac{2d_i}{b-1}\right\rfloor.
```

The canonical exterior state is

```math
I=(0,\delta,(1)_{i\text{ after an overflow}}).
```

If the backward component is exhausted and contains no edge from $I$
whose high digits are all positive, no canonical finite boundary can
reach $B$. This excludes the pattern without tracking palindrome
mismatch marks. An exterior entry alone is insufficient for a positive
Lychrel certificate; its path must additionally accumulate a mismatch
in every phase and pass the exact family checks.

The implementation is
[`one_run_reverse_periods.py`](../lychrelf/one_run_reverse_periods.py).
Complete small edge spaces in bases three, four, and seven agree with
independently generated forward edges, including the first-layer rule.
The known base-four positive control has a complete reverse component
of 429 states and 435 edges and contains a canonical exterior entry.
The base-six period-four alternating control has a complete reverse
component of 175 states and 211 edges with no exterior entry.

The two period-twelve backward probes both reached their 10,000-state
budget without exhaustion. They are exploratory data, not exclusion
certificates. Increasing the forward or backward budget is unnecessary
for deciding these cases because of the following invariant.

## 3. A boundary-independent modular obstruction

### 3.1 Reversal modulo the base minus one

Let $n=b-1$, and let $R_b(N)$ reverse the canonical base-$`b`$ digits of
the positive integer $N$. Since $b\equiv1\pmod n$, both the original
integer and its reversal equal the sum of their digits modulo $n$.
Trailing zeros that disappear on reversal do not affect this identity.
For the reverse-and-add map $`T_b(N)=N+R_b(N)`$,

```math
R_b(N)\equiv N\pmod n,\qquad
T_b^p(N)\equiv2^pN\pmod n. \qquad\text{(3)}
```

This holds for every finite positive integer, with arbitrary carries
and arbitrary intermediate length changes.

### 3.2 A growing one-run return

Write a phase-zero family as the canonical word

```math
N(k)=[U\,d^{k+s}\,V]_b,
```

where $U,V$ are fixed finite digit words, $d$ is the bulk digit, $s$ is
a fixed integer, and $k$ is large enough that the run is nonempty.
Suppose

```math
T_b^p(N(k))=N(k+g),\qquad g\ge1. \qquad\text{(4)}
```

Adding $g$ repeated copies of $d$ increases the digit sum by $gd$,
while leaving the finite boundary words unchanged. Hence

```math
N(k+g)-N(k)\equiv gd\pmod n. \qquad\text{(5)}
```

Combining (3)--(5) gives

```math
\boxed{(2^p-1)N(k)\equiv gd\pmod{b-1}.} \qquad\text{(6)}
```

For an integer congruence $aX\equiv q\pmod n$ to have any solution,
$\gcd(a,n)$ must divide $q$. The unknown finite boundary values may
change $N(k)$, but cannot evade this divisibility condition. Therefore

```math
\boxed{D\mid gd,\qquad D=\gcd(2^p-1,b-1).} \qquad\text{(7)}
```

Equivalently,

```math
\boxed{\frac{D}{\gcd(D,d)}\mid g.} \qquad\text{(8)}
```

This condition is necessary, not sufficient. It applies uniformly to
all finite boundary widths and is independent of nonpalindromicity.
It also applies to an eventual boundary cycle after a finite preperiod,
by choosing the first recurring phase as phase zero.

It is invariant under cyclic phase rotation: $D$ divides the odd integer
$2^p-1$ and is therefore odd. Moving to the next phase replaces $d$ by
$2d\bmod(b-1)$, and multiplication by two is invertible modulo $D$.
Thus $D\mid gd$ holds at one phase exactly when it holds at every phase.

### 3.3 Relation to the bulk period and surviving boundary residues

The familiar bulk-return condition is

```math
(2^p-1)d\equiv0\pmod{b-1}. \qquad\text{(9)}
```

It follows either from the bulk doubling law or by subtracting (6)
for consecutive values of $k$. Equation (7) is an additional condition
on the growth $g$ and does not follow merely from (9).

If (7) holds, divide (6) by $D$. With $a=2^p-1$, its permitted residue
class is

```math
N(k)\equiv (gd/D)(a/D)^{-1}\pmod{n/D}. \qquad\text{(10)}
```

The inverse exists because $\gcd(a/D,n/D)=1$. For $n/D=1$ this is the
vacuous residue class. The implementation computes $2^p$ modulo $n$
and therefore does not need to materialize an exponentially large
integer. Exhaustive small modular tests compare both exclusion and
the surviving residue class with direct enumeration of every $N\bmod n$.

### 3.4 Consequences across the already studied bases

The same invariant provides inexpensive arithmetic filters before any
carry graph is built:

| Base | Recurrent bulk digits | Admissible bulk periods | Necessary growth condition |
| --- | --- | --- | --- |
| 4 | $1,2$ | $2\mid p$ | $3\mid g$ |
| 6 | $1,2,4,3$ | $4\mid p$ | $5\mid g$ |
| 7 | $2,4$ | $2\mid p$ | $3\mid g$ |
| 10 | $1,2,4,8,7,5$ | $6\mid p$ | $9\mid g$ |
| 10 | $3,6$ | $2\mid p$ | $3\mid g$ if $6\mid p$; otherwise no extra growth restriction |
| 13 | $4,8$ | $2\mid p$ | $3\mid g$ |

For example, in decimal with a bulk digit coprime to nine, a six-step
return is impossible since $9\mid g$ but $1\le g\le6$. This independently
explains one earlier graph exclusion. The known base-four six-step
family has $g=3$ and passes the filter, as it must. None of the allowed
entries in this table asserts that its finite boundaries can close.

## 4. Applying the invariant in base six

Here $n=5$. Every nonextreme digit lies in the single orbit

```math
1\longmapsto2\longmapsto4\longmapsto3\longmapsto1.
```

Consequently every one-run period is divisible by four. For every such
period, $2^p\equiv1\pmod5$, so $D=5$. Since $`d\in\{1,2,3,4\}`$ is a
unit modulo five, (7) reduces to

```math
\boxed{5\mid g.} \qquad\text{(11)}
```

At period twelve, the two unresolved alternating patterns have
$g=6$, violating (11). This excludes both, regardless of their different
bulk/overflow alignment and regardless of their boundary widths.

More generally, any base-six cycle with strictly alternating overflows
has $p=2g$. Combining $4\mid p$ and $5\mid g$ requires $20\mid p$.
This excludes all such patterns at periods four, eight, twelve, and
sixteen without constructing a graph. It does not decide period twenty.

## 5. Complete certificate for all period-twelve patterns

The older period-twelve scan had exhausted 4093 patterns and left two
state-limited patterns. Its digests alone are not treated as a complete
independent graph audit. A new artifact rebuilds every graph needed
after applying (11):

| Proof type | Overflow patterns |
| --- | ---: |
| Digit-sum obstruction, $5\nmid g$ | 3237 |
| Complete regenerated carry graphs, $g=5$ or $g=10$ | 858 |
| Total nonzero patterns | 4095 |

The count 858 is $\binom{12}{5}+\binom{12}{10}=792+66$.
These complete graphs contain 27,192 reachable state/mismatch pairs
in total. Every graph is stored in full, including its initial edges,
all reachable nodes, and all outgoing edges. No boundary-width cutoff
is imposed, and no forward state budget is increased.

The independent validator checks all 4095 patterns occur exactly once.
For each modular case it recomputes the integer divisibility argument.
For each graph case it independently enumerates whole high-carry bit
vectors and first digits, checks equality of complete outgoing edge
sets, verifies all edge targets and mismatch updates, and checks graph
reachability and exhaustion. The validator does not import the graph
generator or the modular-obstruction implementation.

The independent audit passed all 858 complete negative graphs and all
3,237 modular exclusions. It checked 28,050 complete edge sets and
27,192 recorded edges, using 11,715 distinct exhaustive integer edge
enumerations after caching repeated states. These counts and the exact
certificate-file checksum are saved in the validation artifact.

Artifacts:

- [`one_run_period_twelve_certificates.json`](../results/one_run_period_twelve_certificates.json)
- [`one_run_period_twelve_validation.json`](../results/one_run_period_twelve_validation.json)

Reproduction:

```bash
python3 scripts/close_one_run_period_twelve.py
python3 scripts/validate_one_run_period_twelve.py
python3 -m unittest tests.test_one_run_modular tests.test_one_run_reverse_periods
```

The previous state-limited files remain accurate records of those
experiments; their two unresolved mathematical cases are now closed by
a separate proof. The next possible one-run period in base six is
sixteen, with growth restricted to five, ten, or fifteen. Other bulk
languages remain open research directions.
