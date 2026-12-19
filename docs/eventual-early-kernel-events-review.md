# Independent audit of the eventual eight-map affine classification

The [eventual early-event theorem](eventual-early-kernel-events.md) and
its saved certificate pass this independent review. No correction to the
producer, the event table, or the sufficient bound `m >= 41473` is needed.
This review concerns K3 through eight maps. It does not address a graph
return horizon or ordinary Lychrel existence.

## Quotients and unbounded carry intervals

For affine total `F(q) = aq+c` and base `B(q) = uq+v`, with u positive,
the quotient eventually equals the floor of a/u. If a/u is an integer
and the residual constant is negative, it instead equals that integer
minus one. This is the one-sided approach to an integer limit from below;
omitting it would give negative digit remainders.

The review reconstructs every candidate without importing or running the
producer. It chooses each quotient by exact evaluation at q = 10^9,
then certifies the two residual inequalities on the entire recorded
half-line:

```text
F(q)-hB(q) >= 0,
B(q)-1-(F(q)-hB(q)) >= 0.
```

For each expression, the slope must be nonnegative and the value at the
certified endpoint must be nonnegative. Those conditions establish the
inequality for every larger q. Thus the numerical probe chooses a
candidate quotient; it is not used to infer that the quotient remains
correct. The limiting-quotient formula is independently compared with
the selected quotient in every division.

All 1,298,656 divisions agree. Of these, 435,544 require the negative
constant correction at an integer limiting quotient. Kernel digit
normalization is also checked as an exact polynomial identity, using
four distinct evaluations for an identity of degree at most three.

## Label coverage, parity, and the period

For H = 8 the common denominator is 256 and the residue period is 512.
For each r = 1 modulo eight in 1 through 505, the review solves

```text
k*r = 384+e modulo 512,   1 <= k <= 512,
64 <= e <= 256
```

by a direct finite search. Since r is odd, the solution is unique.
The candidate label is

```text
T(q) = 2*k*q + (k*r-128-e)/256.
```

Its constant term is odd, and the exact identity

```text
256*T(q)+128+e = k*(512*q+r)
```

holds. Its lower and upper legal-label inequalities are included in the
affine certificate. Legal odd labels uniquely represent residues modulo
the odd modulus m. The 193 e values are distinct modulo m on these
certified tails, so the parametrization has no multiplicity ambiguity.

The imported [sparse-label theorem](odd-kernel-early-labels-review.md)
supplies coverage of omitted labels: the union of failure and head
filters is exactly the interval e = 64 through 256 at denominator 256.
This is a necessary filter; the affine trajectories supply the actual
event classification. The distinction is preserved in the reviewed
producer.

Every one of the 12,352 affine label records and every saved digit/carry
trace hash agrees with the independent reconstruction. The event counts
are compared across all eight lifts of each permitted residue modulo
64. The advertised period-64 count table agrees in all 64 classes.
The proof uses period 512 for its individual affine label coordinates;
neither period is claimed to be a minimal period for every finer object.

## Thresholds and isolated event roots

For a linear nonnegativity constraint `aq+c >= 0` with a positive,
the exact integer threshold is `ceil(-c/a)`, combined with q at least
one. Zero-slope constraints must have a nonnegative constant. The
review recomputes every threshold and verifies its endpoint and, when
the threshold exceeds one, the failure of that individual inequality
one integer below it.

For an event comparison `aq+c = 0` with a nonzero, stable carries alone
are insufficient: a single isolated equality may remain. The producer
raises the threshold strictly above the rational root -c/a. The review
computes this root with exact rational arithmetic and verifies the bound
for either sign of a. Of the 89,632 nonconstant comparisons, 88,384 have
negative slope, so this sign check is material.

All 2,696,128 inequalities and 89,632 nonconstant comparisons pass.
Each recorded candidate threshold equals the maximum of its reconstructed
carry and event-root thresholds. This certifies the particular half-line
construction; it does not assert that every such threshold is the
earliest point where the resulting event counts happen to be correct.

There is exactly one candidate requiring the maximal q threshold 81:

```text
r = 65, e = 255,
1024*q - 81974 >= 0.
```

The displayed expression is -54 at q = 80 and 970 at q = 81. Its
event-root threshold is only three; a digit/carry inequality, rather
than an isolated event root, forces the recorded maximum. The same
inequality occurs twice in that trace.

Since every class requires q at most 81, and

```text
m = 512*q+r,   1 <= r <= 505,   r = 1 modulo eight,
41473 = 512*81+1,
```

the advertised uniform sufficient bound is correct. It is deliberately
conservative and is not claimed optimal. In particular, the exceptional
class r = 65 first meets its q = 81 tail at m = 41537; there is no
allowed r = 65 modulus between 41473 and 41536 that the theorem would
incorrectly include.

The three extra map-seven failure formulas on r = 1 simplify to

```text
(m-33)/32  = 16*q-1,
(7*m-39)/32 = 112*q-1,
(15*m-79)/64 = 120*q-1.
```

They are legal odd labels and match the reconstructed certificate.

## Independent literal controls

The review separately evaluates all 12,352 candidate trajectories at
their own recorded q threshold. These boundaries can be lower than the
common threshold for the corresponding residue class, so these are
different controls from testing only the class-wide bound. First failure,
first head, and first acquisition of both numerical reference pairs agree
in every case.

It also checks every legal odd K3 label in each of the eight moduli

```text
41473, 41481, 41489, 41497, 41505, 41513, 41521, 41529.
```

These complete controls include 332,008 labels, of which 330,464 are
outside the sparse candidate sets. Literal retained-width integer
reversal and addition reproduce the saved first-event table, with no
event outside the candidates and no two-reference-pair acquisition.
These finite checks support the all-label coverage argument; they do
not replace the sparse-label theorem or the affine half-line proof.

## Reproduction

Run the independent checker with

```sh
python3 -B scripts/verify_eventual_early_kernel_events_review.py
```

The [checker](../scripts/verify_eventual_early_kernel_events_review.py)
writes only the new
[review report](../results/eventual_early_kernel_events_review.json).
It neither imports nor reruns the certificate producer. Source hashes
bind the producer, the original certificate and note, this review, and
the imported sparse-label proof. The original files are unchanged.

The review does not classify the bounded exception region, prove an
optimal threshold, assume stationary-root existence, or establish
universal return exclusion.
