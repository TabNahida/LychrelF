# Finite centers exclude fifth entry from the exceptional short width

## 1. Result and exact scope

Let b=224691, m=112345, and let S be the stationary radial root word
of L=74154 pairs. An actual auxiliary Q trajectory beginning at retained
width

    2L-1=148307

cannot first acquire S at time five. More strongly, no actual five-map
trajectory of this starting width can have penultimate prefix P1 and
final prefix S. The obstruction holds already on all448 terminal stacks
of the frozen complete four-row reset-tail product into P1. It therefore
requires no extra assumption about reachability from the exterior roots.

This does not contradict the
[complete fourth-predecessor witness](odd-valuation-three-exceptional-depth.md).
That witness has unrestricted terminal carries and did not close finite
centers. The present result excludes its proposed use for short-width
fifth entry, along with every other possible terminal stack.

Only the specified starting width is covered. Fifth entry from larger
widths, fourth entry from this short width, arbitrary auxiliary
termination, and an ordinary Lychrel construction are not asserted or
excluded by this package.

## 2. Widths, row order, and the exact terminal gates

Write a proposed actual trajectory as

    X0 -> X1 -> X2 -> X3 -> X4 -> X5,
    width(Xj)=2L-1+j,
    prefix(X4)=P1, prefix(X5)=S.

After reflecting the central column of X0, the four-row necessary
prefix path is

    X0* -> prefix(X1) -> prefix(X2) -> prefix(X3) -> P1.

Rows are numbered from P1 outward. Their actual central tasks are:

| Row | Actual map | Source center width | Target center width |
| --- | --- | ---: | ---: |
| 4 | X0 -> X1 | One reflected middle digit | Empty |
| 3 | X1 -> X2 | 0 | 1 |
| 2 | X2 -> X3 | 1 | 2 |
| 1 | X3 -> X4 | 2 | 3 |
| 0 | P1 -> S, namely X4 -> X5 | 3 | 4 |

For a terminal raw row R=(a,d,e,f,p), let C be its actual source
center, written least significant digit first. Add C to its reversal
with incoming carry a. The outgoing carry must equal d. Add the
resulting fixed-width digit word to its reversal with incoming carry e.
The outgoing carry must equal f. If both checks hold, the target center
is the resulting second-addition word followed by the pending digit p.

These are exact boundary conditions, because all radial columns outside
the center have already been fixed by the raw prefix path. Retained
leading zeros are never removed. In particular an empty center does
not erase carries: it closes if and only if a=d and e=f, and then
produces the one-digit center [p].

For the outer row, let its last source state be (a4,d4,e4,f4,p4),
its last target state be R4, and its last input be x4. The exact
reflection gate is

    R4[:4]=(d4,a4,f4,e4),  x4 even.

The actual X0 middle digit is x4/2. This is the frozen central
reflection identity; legal raw input bounds make x4/2 a digit.

The terminal row nearest P1 has the inherited form

    R1=(a,1-a,e,f,1-e+f).

For the final path P1->S, its terminal state can be chosen as

    R0=(0,0,1,F,F), F in {0,1}.

The low second carry is fixed to one by the unchanged final interval
symbol, as in the
[fourth-entry center derivation](odd-valuation-three-fourth-entry-center-filter.md).
The final high carry is chosen by the actual three-digit center.

Thus the exact full-path acceptance rule is: close the reflected outer
edge; start with the empty center and apply R3, R2 and R1 in order;
then close R0 for one choice of F. It is necessary and sufficient for
finite closure of that complete prefix path. Sufficiency follows by
splitting every emitted radial pair sum into legal digits, replacing
the outer last symbol by its half, and closing the listed centers.
The raw columns give the matching output digits, and radial sums
determine the next map independently of the chosen source digit split.

The proof below can stop before the outer reflection and R0 gates,
because even the weaker inner-center conditions have no survivor.

## 3. Complete terminal filtering

The frozen certificate supplies all448 final four-row stacks at the
root, not just the selected fourth-predecessor witness. Its separate
equation validation reconstructed every local product layer. This
package binds those frozen source hashes and reads the complete layer.
It does not infer completeness from a selected path or from a count.

Applying the exact center gates gives:

| Gate | Surviving terminal stacks |
| --- | ---: |
| Full reset-tail terminal superset | 448 |
| Row3 empty-center closure | 64 |
| Row2 one-digit closure, after row3 | 16 |
| Row1 two-digit closure, after rows3 and2 | 0 |

More explicitly, after empty-center closure,32 stacks satisfy the first
addition of row2 and16 also satisfy its second addition. Every one of
the16 remaining stacks has

    R3=(1,1,0,0,56063),
    R2=(0,0,0,0,168506),
    R1=(1,0,1,f,f), f in {0,1}.

The outer row has eight possible forms for each f. Its value is
irrelevant to the obstruction. The saved report retains every complete
terminal stack and its literal closure diagnostics, including all16
surviving indices and the first failing carry.

The empty center produces

    center(X2)=[56063].

Row2 has all four carry bits zero. Its first center addition is

    2*56063=112126 < b.

Its second center addition is

    2*112126=224252 < b.

Appending R2's pending digit produces

    center(X3)=[224252,168506],
    center pair sum t=392758.

Row1 requires first carries (a,d)=(1,0). Its low and high center
positions both add the same pair sum. At the low position,

    t+1=392759 = b+168068,

so the carry into the high position is one. At the high position the
same sum t+1 again forces outgoing carry one. This contradicts the
required high carry d=0. The first-addition center digits would both
be168068, but their outgoing carry is incompatible with the radial
path. Neither the second center addition nor the remaining gates can
repair this mismatch.

A useful algebraic form of the same obstruction is: with a=1,d=0,
a two-digit center pair sum t closes its first addition if and only if
0<=t<=b-2. With a=0,d=1, it closes if and only if b<=t<=2b-2.
Indeed both center positions use t; crossing the low-position carry
threshold changes the carry into the high position. Here a=1 but
t=392758>b-2=224689, giving the contradiction immediately.

## 4. Last-edge reconstruction and independent arithmetic controls

As an additional check on row order and terminal interpretation, the
new script reconstructs every final raw column from the384 stacks in
the frozen preceding layer. It uses the frozen sum-and-difference
inverse solver with required output m=112345, and couples all four
rows. The resulting1152 edges cover all448 terminal stacks exactly
as a set. The script saves each source index, target index, all four
inputs, and the reflection predicate.

Of those1152 edges,128 pass the empty-center condition and32 pass the
subsequent one-digit center. None passes the two-digit center. The
outer reflection condition alone retains160 edges, so reflection by
itself would not establish emptiness. The center obstruction removes
all paths even when that outer condition is omitted.

The center gate is evaluated in two separate ways. The first performs
literal digit-by-digit addition. The second forms the whole retained
center integer, adds its retained-width reversal and incoming carry,
uses division by b^k to extract the outgoing carry, and repeats for
the second addition. This also handles k=0 correctly. The two methods
are compared on every visited gate in the exceptional terminal layer,
and exhaustively on all centers of widths0 through3 in bases3,5,9,
all16 carry quadruples, and pending digits0,1,b-1.

Negative controls detect omitted terminal states, changed pending
digits, an ignored carry mismatch, and either missing empty-center
carry equality. The report records these checks and binds all source
files by SHA256. It is an exact finite computer-assisted argument,
not a proof-assistant formalization.

## 5. Failed routes and what remains open

The existing selected complete Pre^4(P1) witness fails even earlier:
its row3 supplies center [112235], while row2 has first carries (0,1).
The first addition is224470<b, so it outputs carry0 rather than the
required1. Its full exterior-prefix reachability therefore does not
make it a finite fifth-entry witness.

Checking only that selected path would leave the other terminal stacks
unresolved. The full448-stack filter closes that gap. Conversely, once
the entire reset superset has an empty center gate, computing exterior
prefix reachability cannot create a survivor and is unnecessary for
this exclusion.

The complete necessary relation still has a fourth predecessor of P1,
and the prior fifth-row exclusion remains valid. This package separates
those radial facts from actual finite-center closure. The frozen short
boundary analysis had left horizons4 and5; this result removes horizon5
at width2L-1. Horizon4 is a separate full-path problem. Larger retained
widths have different source centers, so the displayed digit obstruction
must not be extended to them without another argument.

## 6. Preservation and reproduction

The baseline is
`results/valuation_three_five_row_checkpoint_verification.json`, SHA256
`cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439`.
The script preserves2346 direct bindings across2331 distinct non-overview
paths before and after evaluation. It adds new files only, reconstructs
only the affected final column, and does not rerun an inherited producer,
complete inverse product, or historical test suite.

```sh
python3 -B scripts/certify_odd_valuation_three_exceptional_horizon_five_centers.py
```

Artifacts: [script](../scripts/certify_odd_valuation_three_exceptional_horizon_five_centers.py)
and [complete gate report](../results/odd_valuation_three_exceptional_horizon_five_centers.json).
