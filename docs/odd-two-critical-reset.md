# Two-critical entry: a two-row reset and one remaining interval

## 1. The result and its remaining gap

Let b=2m+1>=51 be stationary-positive for the retained-width auxiliary map

    v=c+R_n(c),    Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Let S be its stationary radial word, let L be its length, and suppose its
two critical sites are i1<i2 and v2(b+5)=2. Thus m=3 modulo four. The
[interval theorem](odd-interval-pulses.md) writes every possible first
intermediate word of a complete two-map chain into S as P_(ell1,ell2),
where each ell is zero, one, or two. This note proves the uniform result

    Pre^2(P_(0,2)) is empty.                              (1)

Here Pre is the complete necessary L-pair inverse-prefix relation, with
all first and second carry choices and all terminal carries permitted.
Combining (1) with the frozen first-site exclusions leaves precisely
P_(0,1) as the only possible nonstationary first intermediate in a
four-map chain into S whose penultimate word differs from S. Equivalently,
only selection (0,1) can still participate in a fourth avoiding chain.

The new local theorem is stronger than the reset shape originally sought.
At the critical-A boundary put R=(7m+3)/4. For length two, *all* 256 pairs
of inverse rows with normalized pending value R, and every carry bit free,
die within the seven-column critical window. For length one, all 4096
triples of such rows die there. Therefore a normalized reset of the third
row alone would settle the remaining case; alignment of its first carries
and second carries is unnecessary.

The two-row normalized reset is proved below. Its three-row extension is
not proved. This note asserts no uniform fourth-entry exclusion, no
all-width growth bound in this two-critical class, no termination of
arbitrary Q trajectories, and no new ordinary reverse-and-add Lychrel
number. It does not promote finite controls to a uniform reset theorem.

## 2. The local window and its available spatial room

The frozen [single-critical proof](odd-single-critical-depth.md) derives,
after complementing a critical D site to the A model, the following
reference window:

| Relative phase | -2 | -1 | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First-carry class | D | C | A | A | B | C | B | C |
| Normalized r | (7m+3)/4 | (m-1)/2 | m | 0 | 2m-1 | 4 | 2m-10 | 22 |
| Length-one height | 0 | 0 | -1 | 0 | 0 | 0 | 0 | 0 |
| Length-two height | 0 | 1 | -1 | 0 | 0 | 0 | 0 | 0 |

The prescribed output at relative column j is

    y_j=r_j+r_(j+1)+m*(h_j+h_(j+1)).                    (2)

All seven columns are internal to the root word for m>=25: none of the
displayed intervening reference states, or their complements, is the
root A(k=1). The backward equal state at -2 is strictly internal too.

The two critical coordinates are opposite units modulo N=2b+7. The
coordinate multiplier is -2, so their separation is L/2 in each
direction. If that gap d were at most six, N would divide the nonzero
integer (-2)^d+1, whose absolute value is at most 65, whereas N>=109.
Hence the gap is at least seven. A selection at i2 first changes column
i2-2>=i1+5 and does not alter the first site's seven-column window.
The detailed argument is also recorded in the frozen
[two-critical observations](odd-two-critical-reset-observations.md).

## 3. A prefix-local normalized reset for two inverse rows

Write a raw inverse state as (a,d,e,f,p), with normalized value

    rho=p+e-f.

The raw column equations, with next carries (A,D,E,F), imply

    rho+rho'=y+(b+1)*(E-f),      -1<=rho,rho'<=b.       (3)

Put J=i2-2, and consider either selection (0,1) or (0,2). Both required
words equal S in every processed column j<J. Number the inverse rows
from zero, starting with the row reading this prescribed word.

The one-step proof in [stationary preimages](odd-stationary-preimages.md),
Sections 2-3, is prefix-local, including earlier critical sites. Starting
at either Q root, row zero has reference first carries and rho_0=r at
every boundary up to J. Its emitted input word has the bit form

    x_j=S_j+m*(beta_j+d_j-1),     beta_j in {0,1}.      (4)

Digit legality imposes every critical three-bit rule whose neighborhood
is already processed. All earlier critical neighborhoods are complete.
The second site's neighborhood starts at i2-1, after the final processed
position J-1=i2-3. Therefore this bit prefix can be extended to a complete
legal Pre(S) bit word, for example by taking stationary bits thereafter.
This extension is used only for the bit constraints; no extension of the
actual row-one inverse path is assumed.

Row one reads a prefix of that legal bit word. Define its integer height

    h_0=0,    h_(j+1)=beta_j+d_j-1-h_j.

The [three-height induction](odd-repeated-preimage-strips.md), Section 5,
uses only already available raw columns and critical neighbor checks.
It therefore gives h in {-1,0,1} throughout this prefix. Initially the
exact lift is rho_1=r+m*h. The
[exact-lift proof](odd-live-preimage-strips.md), Sections 2-3, shows that
its first second-carry switch can only arrive at r=m-1 or r=m+1 and has
no possible next bit-word edge. Any switch earlier than J is thus
excluded by the existing continuation. A switch on the last edge is
also impossible: at J the reference value is (7m+3)/4 or its complement
(m-3)/4, neither equal to m-1 or m+1 when m>=25. Consequently the exact
lift holds at J without a final-word acceptance assumption.

The local four-mode induction in the interval theorem now applies.
Nonzero height at an equal reference state is possible only in critical
mode P or endpoint mode T. Boundary J is equal, noncritical, and not an
endpoint. Hence its height is zero. After complementation to critical A,

    rho_0(J)=rho_1(J)=R=(7m+3)/4.                    (5)

No first-carry alignment is required of row one. Allowing all first and
second bits in both rows gives a sound 256-state initial superset. This
is the reset needed for (1), and it allows every earlier critical history.

The same argument does not automatically apply to row two: its prescribed
output is the input emitted by row one, which need not have bit form (4).
Replacing it by a word of that form would discard legal histories.

## 4. An unbounded carry-free local calculation

For depth d=2 or 3, start with every stack of rows

    (a,d_*,e,f,R-e+f),       a,d_*,e,f independently in {0,1}.

The stack sizes are respectively 16^2=256 and 16^3=4096. Every pending
digit is legal for m>=25. The producer solves each raw inverse column by

    2x=y-p-a-D-e+b*(A+d_*+E),
    u=x+a-b*A,          v=x+D-b*d_*,
    low=u+v+e-b*E,      p'=u+v+F-b*f.                  (6)

It enumerates all sixteen next-carry choices. It retains precisely those
with 0<=x<=2b-2 and all five digits p,u,v,low,p' in [0,b-1]. The input
x of one row becomes the required output of the next row. No terminal
closure or alignment condition is added.

Write m=64t+r for r=3,7,...,63 and every integer t such that m>=25.
All expressions are affine in t. Every digit inequality intersects an
exact integer interval, allowing an infinite upper endpoint. Division
by two rejects an odd constant only after checking the slope is even;
an odd slope raises an error. Thus no unresolved parity class is dropped.
Intervals attached to identical affine states are merged exactly.

In each residue class the complete counts, including the initial layer,
are

    depth two, length two: 256,124,90,104,56,52,32,0;
    depth three, length one: 4096,1008,768,380,192,64,64,0. (7)

These are 32 complete calculations over unbounded parameter domains,
with 116576 state-domain occurrences. The independent verifier reconstructs
the reference values from the stationary recurrence and solves raw columns
instead by

    u+v=y-p-e+b*E,      u-v=a-D+b*(d_*-A).

Its rational arithmetic, interval intersection, and interval union are
from the frozen independent validator; it imports no producer arithmetic.
It compares every saved affine stack and domain, not just layer counts.

Combining the first line of (7) with (5) proves (1). For a nonzero
selection at i1, the already proved first-site reset and window exclusion
apply before any modification near i2. Thus every selection except (0,1)
is excluded from a fourth avoiding chain. The second line of (7) proves
the precise remaining implication: if every surviving third row at J
has rho_2=R, then the remaining selection is excluded too. It does not
prove that premise.

## 5. Exact finite controls and failed stronger shortcuts

The certificate processes every stationary prefix up to J from all eight
depth-three tuples of actual Q roots, retaining every raw carry choice.
It records every complete layer's cardinality and canonical state digest,
and saves the complete frontier at J. It then processes both selected
critical windows to extinction. The independent checker reconstructs the
root words and all the layers with separate raw-column arithmetic.

The 19 control bases are

    887,1455,1983,2295,2447,2703,2823,3327,3495,4191,
    4247,4727,4911,5463,5847,5927,6015,7743,10047.

They are explicitly selected finite controls. The proof does not depend
on completeness of a census up to any bound. In every control, after
complementation when needed, the boundary is exactly the following
64-state set:

    row 0 = (1,1,0,f0,R+f0),
    row 1 = (1,1,0,f1,R+f1),
    row 2 = (a,d,e,f2,R-e+f2),

with six independent bits. The old single-critical reset had only sixteen
states; its extra first-carry restriction on row two is false here. The
new local theorem deliberately accepts all 4096 normalized-reset states.

A further attempted shortcut allowed the third row's pending digit to
be arbitrary while retaining only rho_0=rho_1=R. Direct raw scouts at
b=55,119,887 left the length-one window nonempty. At b=887, even with
row zero's first carries fixed to (1,1), the successive frontier sizes
were

    908288,454528,85240,142052,127936,106444,170920,70744.

This failed relaxation does not refute a global reset, since its initial
states are not asserted reachable from Q roots. It shows why discarding
the last normalized constraint does not establish the desired emptiness.
The all-normalized calculation (7), rather than that relaxation, is the
certified theorem premise.

There is a possible intermediate barrier worth investigating: in a
two-critical orbit the complemented root D(k=2m-1) lies between the
critical sites at phase L/2. Direct controls at 887,1455,1983 have exactly
64 stationary depth-three states there, all normalized to r=b-2. This
is currently only a finite observation. A generic root-barrier statement
is false: at the final root in base 767 the outer row can have normalized
value 200 as well as 1. Any new barrier theorem must use its actual
two-critical hypotheses.

## 6. Reproduction and preservation

```sh
python3 -B scripts/certify_odd_two_critical_reset.py
python3 -B scripts/validate_odd_two_critical_reset.py
python3 -B -m unittest tests.test_odd_two_critical_reset -v
```

The seven new package files preserve all 3606 non-overview bindings in
`results/threshold_checkpoint_verification.json`, SHA-256
`333022587057aa022c5bda66d4a7a4e6668c5b26d3651663d0ae5a085c385dda`.
The certificate binds this proof, the producer, independent validator,
tests, and frozen prerequisite sources and certificates. The written
reset and temporal deductions are mathematical proofs using the cited
lemmas, not proof-assistant formalizations. No novelty claim is made.
