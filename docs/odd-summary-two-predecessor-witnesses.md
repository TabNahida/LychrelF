# Two-predecessor witnesses: the two missing edges survive

Fix `b=16t+3`, integer `t>=1`, and retain leading zero digits at every
step. The two edges absent from the earlier width-six probe are both
realizable after two genuine Q predecessors, in every base of this
family:

    odd-width 000000 -> 011000,
    odd-width 011011 -> 000011.

Their initial witnesses have width seven. The two subsequent maps
produce the width-nine source of the displayed edge, and a third map
produces its width-ten target. Thus the earlier absence was a width
limitation, not a new provenance exclusion.

The existing provenance theorem gives a universal containing relation
of 30 edges after at least two predecessors. All 30 are attained at
base 19, so this is the exact union of possible edges across the whole
base family: no base-independent edge can be deleted. This note proves
that the two formerly missing edges occur in every base. It does not
assert that all other 28 edges occur in every individual base.

## 1. The sharp universal containing relation

By the [one-predecessor theorem](odd-summary-image-provenance.md), an
actual Q image has the refined 31-edge successor relation. After at
least two maps its summary cannot be `001011`, so removing that source's
single edge leaves the following table at either source-width parity:

| Current summary | Possible next summaries in the containing relation |
| --- | --- |
| `000000` | `000000,000011,011000,011011,100100,111100` |
| `000011` | `000000,111100` |
| `011000` | `100100` |
| `011011` | `000000,000011,011000,011011,100100,111100` |
| `100100` or `111100` | no defined next map |

There are fifteen edges per parity, or thirty on twelve parity-labelled
vertices. The accompanying certificate lists one literal base-19
initial word for each edge and verifies three complete Q maps. Their
initial widths are at most seven. This proves attainment of every
edge in the union over bases, rather than extrapolating from a missing
or present search result.

Edge attainment does not imply concatenation of arbitrary edges into
a realizable path. Nor does this result assert exact attainment at
greater predecessor depth. The source in each witness has two actual
predecessors; no longer past is supplied.

## 2. Uniform 000000 to 011000 witnesses

Digits below are least significant first. For every `t>=2`, put

    X_A(t)=[6t-1,16t+2,2t-4,8t+2,0,4t+4,0].          (1)

All three maps are defined, and

    Phi(Q^2 X_A)=000000,  Phi(Q^3 X_A)=011000.          (2)

For `t>=8`, the certificate proves one constant carry pattern for all
three maps and both six-bit summaries. In this range the last two
literal words are

    Q^2 X_A=[8t-1,8t+5,8t-2,8t-7,8t-8,
             8t-2,8t+5,8t-2,1],
    Q^3 X_A=[16t+2,1,1,16t-20,16t-34,
             16t-19,2,1,16t+1,0].                    (3)

The six cases `2<=t<=7` are checked by literal integer arithmetic;
there is no interpolation across their changing interior carries.
At t=1, use instead

    X_A(1)=[5,18,0,14,0,8,0].                         (4)

Its second and third images are respectively

    [7,13,15,4,3,15,13,6,1],
    [18,1,1,2,14,1,1,2,17,0],

with the summaries in (2). This covers every allowed base.

## 3. Uniform 011011 to 000011 witnesses

For every `t>=4`, put

    X_B(t)=[7t-1,16t+2,16t+2,
            floor((19t+7)/2),5t-3,7t+4,0].            (5)

Then all three maps are defined and

    Phi(Q^2 X_B)=011011,  Phi(Q^3 X_B)=000011.          (6)

The half-integral coefficient is dealt with exactly by parity. For
even `t=2s`, `s>=2`, the base is `32s+3` and the initial digits are

    [14s-1,32s+2,32s+2,19s+3,10s-3,14s+4,0].         (7)

For odd `t=2s+1`, `s>=2`, the base is `32s+19` and the initial digits
are

    [14s+6,32s+18,32s+18,19s+13,10s+2,14s+11,0].      (8)

Each case has one constant carry pattern throughout its half-line.
The certificate explicitly verifies all source digits, three Q maps,
and both observed summaries. This parity split is part of the proof;
an integer-affine formula in t with one constant carry pattern would
not certify (5).

The three remaining parameter values use these literal predecessors:

| t | Base | Initial word |
| ---: | ---: | --- |
| 1 | 19 | `[6,18,6,2,0,7,0]` |
| 2 | 35 | `[13,34,15,1,0,10,0]` |
| 3 | 51 | `[20,50,24,1,0,13,0]` |

Their three maps are verified directly and give (6).

## 4. Why the certificates are unbounded proofs

In each of the three affine cases, the base has the form `B(q)=uq+v`
and every digit is affine in q. Given a proposed column carry k, the
residual digit is `D(q)=L(q)-kB(q)`. The checker verifies

    D(q)>=0,  B(q)-1-D(q)>=0                           (9)

on the entire half-line `q>=q_0`: each affine expression must have
nonnegative slope and nonnegative value at q_0. The carry obtained
from the endpoint is therefore certified everywhere on the half-line.
Induction through the columns proves the three actual Q trajectories.
The first overflow is checked to be zero at each map, and the final
second carry is retained as the appended leading digit.

The same procedure evaluates both first-carry branches and both
second-carry branches of the two observed summaries. There is no
freely chosen interior carry. All finite cases below the three
certified half-lines are separately verified by whole-integer retained
reversal. The certificate contains complete digit and carry traces.

Run:

```sh
python3 -B scripts/verify_odd_summary_two_predecessor_witnesses.py
```

The [report](../results/odd_summary_two_predecessor_witnesses.json)
separates the thirty literal base-19 witnesses, three unbounded affine
certificates, ten finite-prefix cases, and additional independent
integer checks. Its scope flags distinguish exact union-over-bases
attainment from fixed-base completeness and from path realization.
No prior artifact is regenerated. No universal return-cycle exclusion
or ordinary Lychrel claim follows from this finite-depth result.
