# Independent audit of the exact one-step summary relation

The proof in [the successor-language note](odd-summary-successor-language.md)
and its [certificate producer](../scripts/verify_odd_summary_successor_language.py)
support the stated all-width theorem for each `b=16t+3`, integer `t>=1`.
I found no remaining mathematical or implementation error. This review
audits the proof and rechecks its small finite and affine components;
it does not replay the producer's large complete-profile calculation.

## 1. Completeness of the exclusions

Every output is a symmetrized word plus one, retained at one greater
width. It is odd, its new high digit is a bit, and its outside pair
sum is at most b. At odd output width it is also 1 modulo `b+1`.
Thus the six relevant spatial wrapper actions exhaust all possible
outputs, including a width-two output whose remaining center is empty.
The source parity sets and the special empty summary are kept separate.

The exclusion of `011100` is rigorous. Opposite first-carry branches
force `Y+R(Y)=b^w-1`. The low-to-high column induction then forces every
opposite digit sum to be `b-1`: with incoming carry zero, an outgoing
carry one would require a raw column `2b-1`, exceeding `2b-2`.
At even width this contradicts odd integer parity. At odd width it
requires `b+1` to divide four. The other three excluded odd-width
summaries have the indicated neutral second row, giving `V+R(V)=b^w-1`
and `V=3 mod(b+1)`; they require `b+1` to divide eight. Since `b>=19`,
neither divisibility is possible. These arguments leave exactly the
six odd-width and seven even-width candidate summaries.

The finite preimage audit covers all nine wrapper actions on the whole
attainable summary set, rather than only the six output actions. This
is necessary because a source need not itself be an image. Width-one
source exceptions are separately covered by the exact digit seed table.

## 2. Special successor rows

For source `001011`, the neutral first second-carry row gives the literal
output `b^w`. Its width is at least three, and its outside pair sum one
forces summary `000000` at the stipulated bases.

For `011000`, `011001`, and `011100`, the only nontrivial wrapper
preimage is neutral, with inner first carry zero. The next outside
pair sum is b, whose wrapper action is the constant `100100`; its
first carry one prevents a further defined map. The width-one `011100`
case is checked directly. Its stronger exact value `2b^w-1` also holds.

For `000011`, the two possible source configurations give output
outside pair sums `b-1` and zero. The neutral-wrapper image intersected
with either actual image alphabet gives precisely four possibilities;
the zero wrapper contributes `000000`. This establishes the five-state
upper set and excludes both self-following `000011` and successor
`001011` without assigning any free interior carry.

For `000001`, the inner row `01` forces an exact inner second sum,
not merely an interval. The output is

    [(b-1) repeated (w-1) times, b-2, 0]

in low-first order. This gives `011011` at source width one. At odd
source width at least three, removing the neutral output wrapper leaves
an even-width word whose first residues have outside digits
`(b-3,b-2)` for incoming zero and `(b-2,b-2)` for incoming one. Both
branches overflow and the branch-zero second row is `11`; the neutral
wrapper therefore gives `111100`. The final proof explicitly records
these two distinct branches.

These arguments, together with the image alphabet for the unrestricted
rows, exhaust every source summary with first carry zero. They give
20 even-source and 24 odd-source edges as claimed. The parity-specific
table is a union over all source widths of that parity; it does not
claim that every edge occurs at every individual width.

## 3. Uniform witnesses and implementation

All 44 recipes have legal affine digits for every real `t>=1`, hence
at every allowed integer parameter. In each column the value at one
only proposes a carry. The producer subsequently proves both residual
digit inequalities by checking a nonnegative slope and nonnegative
value at one. These are necessary and sufficient for an affine
expression to be nonnegative on the entire half-line. The carry is
therefore certified over the whole parameter range, not inferred from
a single sampled base.

Column induction certifies both first-carry branches and both second
incoming branches on their corresponding actual residues. Ordinary Q
uses first incoming zero and second incoming one, and appends the
actual final carry as the new digit. The recipe-edge set is compared
for equality with the complete table and checked for duplicates.
Together with the upper proof, this establishes exact attainment of
every edge and every member of each image alphabet.

The companion review checker reruns only the producer's finite upper
checks and affine inequalities. Its independent integer controls use
whole-number retained reversal to inspect all 2128 radial profiles at
base 19 through width four and all 44 recipes at five selected
parameter choices, including `t=10^25`. These checks exercise genuine
outputs and the larger symmetrized-plus-one image language separately.
They are finite corroboration of the all-parameter proof.

## 4. Scope and reproducibility

The induced image-source graph has 39 edges on 13 parity-labelled
vertices. An arbitrary-word witness for an edge need not have a Q
predecessor. Therefore neither individual image-source edge attainment
nor concatenated path attainment follows from the 44 witnesses. The
note expressly preserves this distinction. Infinite abstract paths in
the relation prove neither an infinite actual Q trajectory nor a
Lychrel number, and the result is not a universal D4 return exclusion.

Run:

```sh
python3 -B scripts/review_odd_summary_successor_language.py
```

The [review report](../results/odd_summary_successor_language_review.json)
binds the reviewed proof and producer, its spatial-algebra dependency,
and these review files by SHA-256. No earlier report is regenerated.
