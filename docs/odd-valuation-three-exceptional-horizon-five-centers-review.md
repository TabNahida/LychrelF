# Independent review of the exceptional horizon-five center obstruction

## 1. Verdict and scope

The [horizon-five center package](odd-valuation-three-exceptional-horizon-five-centers.md)
passes independent mathematical and exact computational review. In base
224691, no actual five-map chain of initial retained width 148307 can
have penultimate prefix P1 and final prefix S. Consequently first entry
into S at time five from that width is impossible.

For the final consequence, a proposed first entry has a nonstationary
penultimate word. The complete interval theorem restricts it to P1,P2,P3.
Its four incoming necessary rows, including the centrally reflected
first source, exclude P2 and P3 using the frozen two-row and three-row
obstructions. Thus it must be P1, exactly the case analyzed here.

This review imports the frozen, previously reconstructed complete
four-row tail layers. It independently reconstructs the affected last
column and evaluates every terminal center by a separate carry-constraint
solver. It does not import the new author's script, its center routines,
or its inverse-column helper. No complete inherited product is rerun.

The reviewer authored the earlier exceptional prefix product and the
new horizon-four package, but did not author this horizon-five center
analysis. The inherited product's completeness remains a bound, reviewed
dependency; this review newly checks how all of its terminal states are
used. No ordinary reverse-and-add construction follows.

## 2. Center widths and carry semantics

With L=74154 and initial width 2L-1, the actual centers progress from
the reflected source middle digit to widths 0,1,2,3,4. Therefore rows
three, two, and one, numbered from P1 outward, act respectively on an
empty center, a one-digit center, and a two-digit center. The final
P1-to-S row acts on the resulting three-digit center.

For a terminal raw state (a,d,e,f,p), each addition is a fixed-width
addition on the center. Its first low/high boundary carries are a,d;
its second low/high boundary carries are e,f. The produced center is
the second-addition digit word with p appended as its most significant
digit. In particular p is not replaced by the outgoing second carry.
It is the pending output digit already supplied by the surrounding
radial columns.

At width zero, there are no center columns to change either carry.
The exact conditions are a=d and e=f, and the output center is [p].
Discarding the carries because the center is empty would admit false
paths. Retained leading zeros at positive widths are equally important:
the number of center columns is fixed by the actual widths, not by the
canonical integer representation.

The outer reflection gate replaces the synthetic final radial sum by
one actual digit. Its input must be even and its target bits must be
the reversed first/second carry pairs. Legal raw bounds make half the
input a legal digit. Combined with the sequential center closures and
one final P1-to-S high carry, these gates are necessary and sufficient
for closing a fixed complete prefix path. Pair-sum splitting introduces
no further compatibility constraint because the next Q image depends
on the pair sums and literal center.

For exclusion, only necessity is required. The paper correctly stops
before outer reflection and before the final P1-to-S gate, because the
remaining necessary inner gates already have no survivor.

## 3. Complete coverage and the decisive contradiction

The bound frozen certificate contains 384 penultimate stacks and all
448 terminal stacks. The new author's terminal records occur in exactly
that complete terminal order, with no omission or duplication. The
review reconstructs all sixteen target-bit choices in every coupled
last-row column by solving directly for twice the input. It obtains
1152 last edges and covers precisely the same 448 target stacks.

Independent center propagation gives

    448 terminal stacks,
    64 after the empty center,
    16 after the one-digit center,
    0 after the two-digit center.

Within the empty-center survivors, 32 pass the first one-digit addition
and 16 also pass its second addition. All 16 remaining stacks have

    row3=(1,1,0,0,56063),
    row2=(0,0,0,0,168506),
    row1=(1,0,1,f,f), f in {0,1}.

The free outer row contributes eight forms for each f. The actual
center sequence is forced:

    [] -> [56063] -> [224252,168506].

The one-digit first and second sums are 112126 and 224252, both
strictly below the base. The two-digit pair sum is then 392758.
The inner row's first incoming carry is one, so both successive
positions have total

    392758+1=224691+168068.

The first addition therefore ends with carry one, contradicting the
required carry zero. The mismatch occurs before the choice of the
inner row's second high carry can matter. The pending digit appended
after the second addition cannot repair a failed first carry.

The paper's general two-digit criterion is also correct. If the two
digits sum to t, with incoming/outgoing first carries (1,0), closure
requires and is implied by 0<=t<=b-2. At t=b-1 or above, the first
position produces carry one and the second cannot end at zero. For
carries (0,1), closure is exactly b<=t<=2b-2. Thus the exceptional
pair sum violates the required interval by a large strict margin.

The selected frozen fourth-predecessor witness is only one of the 448
cases. It fails earlier because its one-digit source is 112235 and its
next row requires first high carry one, whereas 2*112235=224470<b.
The full terminal coverage, rather than that selected example, proves
the theorem.

## 4. Independent computation and negative controls

For a center digit word and an incoming carry, the reviewer enumerates
every internal/outgoing bit-carry sequence. A sequence is legal exactly
when subtracting b times each next carry gives legal output digits at
every position. There is exactly one legal sequence. Applying this
constraint solver separately to the two additions yields all first and
second digits and outgoing carries, including diagnostic fields on
rejected centers. It uses neither the author's divmod loop nor the
author's whole-center reversal function.

Every one of the 448 terminal diagnostic records is compared exactly.
The distinct edge and state counts are kept separate: 128 last edges
pass the empty center, 32 pass the following one-digit center, and
none passes the two-digit center. Outer reflection alone retains 160
edges. The joint reflected counts are also reproduced.

The independent solver rechecks the finite control tables in bases
3,5,9 for widths 0 through 3. For each source word and low carry
pair (a,e), the legal high carry pair is unique. Thus exactly one
quarter of the 16 carry quadruples is accepted, for every pending
digit. The report compares all 48768 specified cases, retaining the
empty width and leading zeros.

The author's omission and changed-pending negative controls check the
frozen terminal commitment; they are integrity controls, not independent
alternative-center proofs. This review strengthens them operationally:
it changes the reported terminal list, a pending digit, acceptance of
the incompatible center, and the final-edge list, then verifies that
the full independent comparison rejects each altered report. Separate
empty-center examples reject either missing carry equality. No
mathematical correction to the author's result is required.

## 5. Composition limits and preservation

This result removes horizon five at width 2L-1. The separate
horizon-four obstruction removes the other surviving short-boundary
horizon. Together with the frozen earlier-horizon and temporal bounds,
those results make the complete entering language at width 2L-1 empty.
Any still shorter defined trajectory would have to pass through that
width before acquiring an L-pair exterior, so it cannot enter either.

An actual fifth-entry witness at width 2L is a different theorem with
different center widths, and is being reviewed separately. Its existence
would be compatible with the present exclusion and would make 2L the
minimum entering width. This review does not certify that witness or
extend the displayed center contradiction to its width. Likewise, the
all-width stripping coefficient requires the separate minimum-width,
temporal, and no-recovery composition; it is not asserted by the
horizon-five terminal filter alone.

The review preserves the baseline
`results/valuation_three_five_row_checkpoint_verification.json`, SHA256
`cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439`:
2346 direct bindings across 2331 distinct non-overview paths remain
unchanged. Only this new review note, script, and report are written.

```sh
python3 -B scripts/review_odd_valuation_three_exceptional_horizon_five_centers.py
```

The [source-bound report](../results/odd_valuation_three_exceptional_horizon_five_centers_review.json)
records complete terminal and final-edge comparisons, center diagnostics,
negative controls, and the exact scope of this independent review.
