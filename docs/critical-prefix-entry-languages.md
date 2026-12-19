# Critical-prefix entry languages and lost temporal information

The prefix ending one pair after the first critical column does not, in
every positive odd base, have a finite entry rank in the unrestricted
prefix relation. Base 5 already has a five-cycle with an exit to the
target. Every edge of this example has an actual finite-center
realization. These separate realizations do **not** establish a single
compatible orbit with an arbitrarily delayed entry.

For bases 147 and 515, the complete first twelve avoiding inverse layers
are nonempty and pairwise disjoint. Their union contains no directed
cycle. This is a bounded diagnostic, not a proof that later layers are
empty or that short kernels cannot cross the critical cut.

## Relation and target

Let \(c\) be the zero-based first index of the stationary ray at which
the second column sum is \(b-1\). Set \(p=c+2\) and
\(T=S[:p]\). Thus the target includes the critical pair and its next
pair. For words of exactly \(p\) radial pair sums, write \(X\to Y\)
when the raw two-addition carry equations have a path from either root
\((0,0,1,0,0)\) or \((0,0,1,1,1)\), with unrestricted terminal
carry state. Define

\[
A_0=\{T\},\qquad A_{d+1}=\operatorname{Pre}(A_d)\setminus\{T\}.
\]

Membership in \(A_d\) means that a length-\(d\) path reaches the
target while avoiding it at every earlier vertex. The underlying DAG
implementation is the existing `LanguageDAG.preimage`; the new report
exports its complete deterministic acyclic languages, including every
symbol edge and the root of each layer.

If an actual source already has at least \(p\) genuine radial pairs,
its next prefix is an edge of this relation. A bound from these layers
would therefore apply only after that width threshold, and would still
need the finite-center argument at the threshold. No such complete
bound is established here.

## Every individual prefix edge closes with a finite tail

For any odd \(b=2m+1\ge5\), the following low-first tails have the
constant summaries shown. The definition of the six-bit summary is in
[center-carry-summary.md](center-carry-summary.md).

| Tail digits | Summary \(\Phi\) | Outgoing first/second bits |
|---|---|---|
| \([0]\) | `000000` | \((0,0)\) |
| \([0,m+1]\) | `011011` | \((0,1)\) |
| \([1,b-1]\) | `100100` | \((1,0)\) |
| \([b-1]\) | `111111` | \((1,1)\) |

These identities hold for both incoming first carries and both incoming
second carries. For the two-digit second row, incoming first carry
\(\alpha\) gives residues \((m+1+\alpha,m+1)\), whose sum is
\(b+1+\alpha\). For the third row, the
first carry is one and the residue pair sum is at most two, so the
second carry is zero. The one-digit rows follow immediately from
\(0\le3<b\) and \(2(b-2)\ge b\).

Given a terminal raw state \((a,d,e,f,k)\), choose the tail with
constant outgoing bits \((d,f)\). Split every exterior pair sum into
legal digits, for example with low digit \(\min(x,b-1)\). This tail
closes the first and second carry chains, so the raw path is realized by
an actual retained-width source of width \(2p+1\) or \(2p+2\).
Conversely, any actual finite-tail realization supplies a raw path.
Thus the unrestricted prefix relation is exactly the existential
one-step finite-tail relation for these bases.

The tail must be chosen separately for each edge. After a genuine
\(Q\) step, the next interior has a determined value and width; it
cannot be replaced freely by the tail chosen for the next edge. This
is the temporal information missing from the prefix graph.

## An explicit base-five waiting cycle

Here \(c=1\), \(p=3\), and \(T=(3,2,3)\). The following cycle
uses only one-digit tails; the last column specifies the source's
innermost digit for that individual edge.

| Source prefix | Output prefix | Tail digit |
|---|---|---:|
| \((2,1,4)\) | \((0,8,8)\) | 4 |
| \((0,8,8)\) | \((2,4,7)\) | 4 |
| \((2,4,7)\) | \((2,0,4)\) | 0 |
| \((2,0,4)\) | \((0,5,4)\) | 0 |
| \((0,5,4)\) | \((2,1,4)\) | 0 |

From the first vertex, an exit path is

\[
(2,1,4)\to(0,8,8)\to(2,4,7)\to(2,1,1)
\to(0,7,5)\to(2,2,2)\to(1,0,1)\to(3,2,3).
\]

Its seven tails are respectively \(4,4,4,4,0,4,4\). Hence
\((2,1,4)\in A_{5j+7}\) for every integer \(j\ge0\). This
rules out a finite unrestricted prefix entry rank in base 5. It does
not construct a finite seed with arbitrarily delayed actual entry and
does not assert short-kernel ancestry.

The report saves all twelve edge witnesses, including source and output
integers, their full retained digit words, the tail summary, and every
raw carry state. Each is independently checked using literal
fixed-width integer reversal and addition.

For a complete tiny control, the script enumerates all \(9^3=729\)
base-five radial triples. Four constant tails suffice to obtain the
entire relation. Every result is compared with independent forward
column equations and literal integer arithmetic. Exactly 74 vertices
can reach \(T\); their maximum shortest distance is 10. Removing the
target leaves a 50-vertex nonempty cycle core. Despite these delayed
entries, the target itself has no path that leaves and subsequently
returns: its only other successor is \((3,2,2)\), outside its basin.

## Bounded controls in the principal bases

The following table records complete layers, not sampled words.

| Base | Stationary period | First critical index | Target length | \(|A_{12}|\) |
|---:|---:|---:|---:|---:|
| 5 | 8 | 1 | 3 | 28 |
| 51 | 36 | 9 | 11 | 16,166,208 |
| 147 | 42 | 9 | 11 | 35,587,328 |
| 515 | 120 | 13 | 15 | 192,651,264 |

For each base, the entire fixed-prefix language at this length contains
exactly two words: \(T\), and \(R\) obtained by replacing its last
pair by \(b-1\). The word \(R\) is absent from all twelve avoiding
layers. The target belongs to \(\operatorname{Pre}(A_0)\), but not
to \(\operatorname{Pre}(A_d)\) for \(1\le d\le11\). The latter
is only a bounded absence of leave-and-return paths in bases 51, 147,
and 515; the complete base-five graph proves it at every depth there.

For bases 147 and 515, let \(U=A_1\cup\cdots\cup A_{12}\).
Starting with \(C_0=U\), repeatedly compute
\(C_{j+1}=C_j\cap\operatorname{Pre}(C_j)\). These languages become
empty after exactly twelve passes. Consequently the induced graph on
\(U\) has no cycle. The union sizes are 69,918,335 and 469,089,279,
respectively. Both sets of twelve avoiding layers are pairwise
disjoint. These facts exclude the base-five waiting mechanism within
this bounded part of the inverse graph, while leaving deeper inverse
languages unresolved.

The exact first-defect gate and critical-cut barrier remain prerequisites
for interpreting any prefix growth; see
[stationary-defect-repair-gate.md](stationary-defect-repair-gate.md) and
[stationary-block-repair-gate.md](stationary-block-repair-gate.md).
Nothing in the present experiment excludes critical-cut crossing by an
actual \(K_3\) or \(K_4\) orbit at its prescribed horizon.

## Reproduction

Run `python3 -B scripts/explore_critical_prefix_entry_languages.py`. It
regenerates only `results/critical_prefix_entry_languages.json`, binds
the source files by SHA-256, and checks sixteen constant-tail controls,
four complete twelve-layer calculations, the two induced cycle-core
calculations, and the complete base-five graph. Previous census and
trajectory files are not regenerated.
