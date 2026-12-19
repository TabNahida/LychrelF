# An actual fifth-map first entry in base 224691

## 1. Result and distinction from the earlier prefix witness

In base b=224691, the stationary root has L=74154 pairs. This note
constructs an actual retained-width Q trajectory starting at width

    n=2L=148308

whose first stationary S occurrence is exactly at time five. All five
maps are defined. The initial leading digit is112344, so this source's
canonical and retained widths agree. The later maps retain leading zeros
as required by Q; they are not identified with ordinary reverse-and-add.

Together with the frozen universal conditional bound five, this proves
that bound sharp for actual Q trajectories in the one-critical,
stationary-positive, valuation-three class. The previous result established
sharpness only for the necessary prefix relation. The present literal
finite-center construction closes that particular gap.

No minimal-width assertion, infinite Q orbit, or new ordinary Lychrel
construction follows from this package alone. Separate mathematical and
implementation review is recorded in new reviewer files when completed.

## 2. Exact source specification

Put m112345, N449389. The stationary word S is specified by its
ordinary modular root: start w0=224697 and iterate w_(j+1)=-2w_j
modulo N for0<=j<L. Decode its raw states by the frozen coordinate
table in the [exceptional-depth note](odd-valuation-three-exceptional-depth.md),
and use S_j=b(1+d_j)-k_j-1-d_(j+1).

The earlier complete fourth-predecessor witness has a stationary prefix
through reset R=74130, with one outer input change at R-1, followed
by a saved24-column tail. Define a radial source A of L pair sums:

* A_j=S_j for j<R-1.
* A_(R-1)=7021.
* A_(R+t) is the outermost input of column t in the frozen24-column
  fourth-predecessor witness, for0<=t<24.

This specification uses an explicit finite recurrence and a frozen
finite list. It defines one fixed finite integer, rather than a family
whose parameter changes along the trajectory. To split its pairs,
write the source digits least significant first and set

    x_j=floor(A_j/2),
    x_(2L-1-j)=A_j-floor(A_j/2).

Every A_j is a legal radial symbol, so both digits are legal. The
leading digit is112344>0. The certificate lists every deviation from
S and the canonical SHA256 digest of this exact digit word. Decimal
expansion of the enormous integer is unnecessary for specifying it.

## 3. The decisive terminal carry changes

The old four-row witness's terminal states, ordered from the P1 target
outward, were

    (1,0,0,0,1), (0,1,1,0,56160),
    (1,1,0,0,112235), (0,0,0,0,210162).

Change only the final high second carry f in rows one and three from
zero to one, increasing the corresponding pending digit by one. The
new terminal stack is

    (1,0,0,1,2), (0,1,1,0,56160),
    (1,1,0,1,112236), (0,0,0,0,210162).             (1)

Every preceding state and every emitted input symbol stays unchanged.
For a raw last column, changing its target high second carry F changes
only p'=u+v+F-bf. It does not change u,v, the output low digit, or
the emitted input. Thus the two modifications preserve the last-column
coupling. Their pending digits remain legal. A separate raw-column
check in the producer confirms these exact final edges.

The earlier frozen witness already starts at legal exterior roots and
has a complete prefix. Therefore (1) remains a complete-root path with
the same outer source radial word. Unlike its old terminal choice,
(1) closes the finite centers below.

## 4. All five actual centers

For a terminal raw state (a,d,e,f,p) and source center digits c,
perform the center's first reverse-and-add with incoming a and require
outgoing d. Perform the second addition with incoming e and require
outgoing f. Append p as the high center digit. This is the exact
center closure of the surrounding raw row.

Starting with the empty center at width2L and applying rows four,
three, two, one of (1), the low-first center sequence is

| Time | Retained center width | Center digits |
| ---: | ---: | --- |
| 0 | 0 | [] |
| 1 | 1 | [210162] |
| 2 | 2 | [166577,112236] |
| 3 | 3 | [108246,108245,56160] |
| 4 | 4 | [104122,208290,104123,2] |
| 5 | 5 | [208250,175445,175445,208249,0] |

For the last P1->S map the terminal state is (0,0,1,0,0).
Every displayed first-sum and second-sum carry agrees with its required
terminal bit. In particular, the width-zero source needs a=d and e=f;
the fourth row has both equalities. At the next one-digit closure,
changing row three's high second carry was essential. At the later
three-digit closure, row one's changed high second carry is essential.

The full containing terminal set has448 stacks. Filtering it forward
from the empty center gives counts

    448 ->112 ->32 ->16 ->2.

Both final stacks also close P1->S. They differ only in the equal
second-carry pair of the outer row and give the same center trace.
The selected one is reached by the explicit modified frozen path.
These counts are useful controls; existence is proved by the specified
path and literal additions, not by assuming arbitrary local reachability.

## 5. Literal full-word verification and first-entry time

The producer constructs all148308 source digits and performs five
complete Q maps by digit-by-digit reverse-and-add. Every first sum
has overflow zero. Each second sum starts with carry one and appends
its final carry as the new retained digit. The five maps check

    2*(148308+148309+148310+148311+148312)=1483100

addition columns. Each full output radial word is compared with the
corresponding row of the saved coupled witness; the penultimate word
is exactly P1 and the final word is exactly S. The S-presence flags are

    false, false, false, false, false, true.

Thus time five is the actual first entry, not merely an upper bound
or a local-center feasibility result. The certificate saves the source
recipe, all source deviations, each complete digit-word hash, each
radial hash, all centers, both carry outcomes per map, and the exact
column total. It remains compact without discarding any reproducibility
information.

The independent review should reconstruct the source using a distinct
stationary recurrence, read the source recipe rather than the author's
runtime functions, perform all literal additions independently, and
compare the complete saved hashes and first-entry flags. Source hashes
and finite-center arithmetic do not replace these full-word checks.

## 6. Failed inference, preservation, and reproduction

The original unrestricted fourth-predecessor witness did not establish
an actual fifth entry. Its old terminal high bits fail one of the
center carries. Treating terminal freedom as an automatic closure would
have been invalid. Here two particular legal bit changes are explicitly
chosen and every resulting center and full word is checked.

Conversely, exclusion of a short-boundary horizon-five entry would not
exclude this example: its initial width is2L, one digit larger than
2L-1. That width difference changes every terminal center length.

The preserved baseline is
`results/valuation_three_five_row_checkpoint_verification.json`, SHA256
`cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439`.
All2346 direct bindings across2331 distinct non-overview paths remain
unchanged. The earlier prefix product and historical test suites are
not rerun. Only new files are written.

```sh
python3 -B scripts/certify_odd_valuation_three_actual_fifth_entry.py
```

The [certificate](../results/odd_valuation_three_actual_fifth_entry_certificate.json)
is generated by the [producer](../scripts/certify_odd_valuation_three_actual_fifth_entry.py).
No proof-assistant formalization is claimed.
