# Independent review of the scalar pulse projection and logarithmic transient

## Review outcome and scope

The scalar first-hit theorem in [the scalar projection note](odd-pulse-scalar-projection.md)
and the closed-frontier theorem in [the transient note](odd-pulse-logarithmic-transient.md)
were reviewed independently against the raw carry equations. No mathematical
error was found in either theorem, the four boundary constructions, the
three-column A-block extinction criterion, or its complemented D version.
The implementations and tests were also inspected. This review concerns the
stated incoming-superset tail; it does not establish root-to-seed equality,
uniform endpoint exclusion, uniform extinction, or the third normalized reset.

## Scalar edges and the first boundary

For an interior source `rho` and interior difference `t=y-rho`, the raw
normalized law forces `E=f`. If `A!=d`, then

    u-v=a-D+b*(d-A)

has absolute value at least `b-1=2m`. Since both digits belong to `[0,2m]`,
this requires the extreme pair `{u,v}={0,2m}`, whose sum makes the normalized
target either 0 or `2m`. This contradicts interiority. Consequently `A=d`,
and parity uniquely determines `D=(t-a) mod 2`.

The displayed formula for the input and both first-addition digits is
therefore necessary. Conversely its digit bounds hold for every source
first-carry pair, every source `e`, and both choices of `f` and target `F`.
In particular the formulas `low=t+e-f` and `p'=t-f+F` are valid, including
`t=1` and `t=2m-1`. Every resulting normalized target has both values of its
second carry and its complete raw fiber. This is the property needed to
iterate an existence projection: equality of scalar sets alone would not
have been enough.

The four first-boundary rows were checked by direct substitution. With
`A=d`, `D=a`, `x=m-a+b*d`, all have `u=v=m`. The required tuples
`(source e,source f,E,F)` are respectively

    target 0:   (1,1,1,1),
    target 2m:  (0,0,0,0),
    target b:   (1,0,1,0),
    target -1:  (0,1,0,1).

Their differences `y-rho` are `0,2m,-1,b`. The source pending digits are
legal because the source is interior. The input satisfies `0<=x<=4m`
even at `m=1`; the extreme case `a=0,d=1,m=1` gives `x=4m`.
Thus no scalar first-boundary event is a false positive caused by missing
first-carry choices. No assertion about continuation after that event follows.

As a separate literal-forward control, all 16,384 such midpoint witnesses
were checked for every odd base 3 through 65, every interior source value,
and all four fixed source first-carry pairs. The verifier used the frozen
forward `stationary_plateau_buffers.transitions`, which computes digits by
`divmod`, rather than the new scalar routine or inverse solver. The ordered
witness digest was

    b12922f587850ddc9bb1e8401493d0463d010e6c1fe5f25cbb6de78f9c68f194.

The one-residue claim also follows exactly: before a boundary, target values
are `C_j+f*m-rho`, so the residue evolves as `s'=C_j-s mod m`. The strict
interior has at most two representatives of one residue; when the residue
is zero only `m` is allowed. This yields the stated 16-row bound, with its
boundary-free restriction intact.

## Safe-prefix induction and its margin

An independent calculation at even phase `2j` gives

    P_j=6*4^(j-1)-4j-1,
    Q_j=12*4^(j-1)-4j-3.

These are exactly `H_(2j)` and `H_(2j+1)` in the transient note. The scalar
frontiers are `(m-P_j)/2,(3m-P_j)/2` at even phases after the seed, and
`(m+Q_j)/2` at odd phases. The first-carry calculation gives the additional
flags claimed in that note: `(1,0)` and `(1,1)` at even phases, and `(0,1)`
at odd phases. Each has both second carries and the full legal raw fiber.

The stronger safe condition `m>=H_T+6` was checked in both induction steps.
The discarded even-to-odd candidates are at most -3, so none is the
exceptional legal difference -1. The retained odd-to-even candidates lie
strictly inside `(0,2m)`. The reference-class bounds also hold: for `t>=3`,
`H_t+6-z_t=z_t-2t+5>=5`. Thus the alternating B/C reference path and its
constant inner first carries `(0,0)` have genuine digit legality.

The initial normalized reference value is odd, but every target reference
value from phase three onward is even. This distinction is correctly
retained in the reviewed text. The local examples at `(m,t)=(39,5)` and
`(83,6)` correctly demonstrate why the safety margin cannot simply be
removed.

The no-constant-window conclusion has the appropriate scope. For every
fixed phase, the proved prime-power family eventually satisfies the safe
condition and has critical separation exceeding that phase by more than
two. Therefore the incoming-superset tail has arbitrarily long surviving
prefixes within the relevant interval. This is not a root-reachable
counterexample and does not prevent extinction before its second critical
boundary.

## Three-column extinction interval

The three A-block reference updates are `2m-2r`, `4r-2m`, and `6m-8r`.
The required output alphabets reduce successively to candidate sets

    {alpha,alpha+m,alpha+2m}, {beta-m,beta}, {gamma,gamma+m}.

Under the note's inequalities only `alpha`, then `beta`, can survive;
the last two candidates both exceed `b`. The discarded negative candidate
is at most -2, so the proof does not erase an exceptional -1 branch.
This is a valid extinction proof even when the initial scalar frontier is
only a subset of the two displayed values and has restricted raw carries.

The robust interval bounds were independently recomputed:

    9m/8+1 <= alpha <= 39m/32+1,
    3m/32-2 <= beta <= 7m/32-2,
    gamma >= 67m/32+3.

Together with `m>=35`, these imply every stated integer inequality. The
reference values and both starting scalar values are also interior.
Complementation sends `r` to `2m-r`, the discrepancy `s` to `-s`, and an
alphabet `{C,C+m}` to `{3m-C,4m-C}`. This verifies the corresponding D-block
claim. An eventual visit with controlled discrepancy remains unproved.

## Code and evidence inspection

The scalar implementation rejects boundary source values, preserving the
first-hit contract. Its occupancy update retains the endpoint exchange and
reports boundaries separately. The tests compare full interior fibers,
not just scalar cardinalities, and check the occupancy recurrence including
boundary events. Their independent inverse-column solver is separate from
the scalar implementation.

The large-family validator decodes the reference from its modular coordinate,
advances two complete raw rows, checks the whole product of legal raw fibers,
and compares both scalar sets and old projected cardinalities at every layer.
Its assertions retain the frozen distinction between a tail replay and actual
root-to-seed reachability. Its completed output, rather than this source
inspection alone, is the evidence for any reported 26-case replay count.

The transient tests reconstruct the reference carries separately, advance raw
fibers, include threshold endpoint counterexamples, and test the extinction
criterion from every possible first-carry pair at both initial scalar values.
These controls support the implementation; the unbounded claims rest on the
reviewed algebra.

## Retained endpoint-exclusion attempts

A local endpoint cannot be excluded merely from the pulse seed. For example,
base 55 has the following raw outer-row path, written `(a,d,e,f,p)`:

    (1,0,1,1,13) -> (0,1,1,1,16) -> (1,0,1,1,6)
      -> (0,0,1,0,4) -> (0,0,1,0,54).

The row inputs are `34,85,29,27`; its required outputs are `29,22,11,4`,
which belong to the respective seed-tail alphabets. Direct forward columns
verify all four edges. The last normalized value is 55. This does not refute
the qualifying endpoint-exclusion question: modulo 117 the critical-A
coordinate 87 has gcd 3, whereas the stationary root coordinate 61 is a
unit, so this critical orbit cannot be the root orbit.

There is also an infinite family of local threshold hits. For integer
`n>=3`, put

    m=3*4^(n-1)-4n+3,
    b=3*2^(2n-1)-8n+7.

Set `j=n-1`. Then `m=Q_j+2`, and at phase `2j` the lower scalar value is
`(m-P_j)/2=3*4^(j-1)`. The smaller output is one less than this value.
All earlier phases lie in the proved interior prefix, and the reference
remains B/C at this step. Hence a legal difference -1 produces normalized
target `b` at relative phase `2n-1`. This family shows how threshold
exceptions arise; it is not asserted to consist of qualifying bases.

A finite arithmetic scout checked `2<=n<=20`. For moduli coprime to 15 it
used complete baby-step/giant-step membership tests for `-1`, `5`, and
`-10/3` in the subgroup generated by `-2`; moduli sharing a factor with 15
cannot have the critical coordinate in the root orbit. No qualifying
stationary-positive two-critical member was found in that range. The
absence of such a member in a finite range supplies no arithmetic exclusion
for the whole family, and no uniform endpoint-exclusion claim is made.

The finite threshold-family experiment and all 18 raw endpoint witnesses
are reproducible with

    python3 -B scripts/explore_odd_pulse_threshold_family.py

The output is `results/odd_pulse_threshold_family_exploration.json`. The
subgroup solver uses an exponent box covering `[0,N)`, which contains a
representative of every element of the cyclic subgroup modulo odd N; it
therefore certifies finite membership and absence for each tested modulus.
The report retains explicit exponents for positive membership answers and
layer digests for the raw seed-tail endpoint paths.
