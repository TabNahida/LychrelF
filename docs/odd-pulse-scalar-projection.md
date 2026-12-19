# Exact scalar projection up to the first pulse-tail boundary

## 1. Scope and statement

The [pulse-memory reduction](odd-pulse-memory.md) leaves one inverse row
reading either `C_j` or `C_j+m` at each column, in base `b=2m+1`. Its
normalized state is `(a,d,e,rho)`, representing all legal raw rows
`(a,d,e,f,rho-e+f)`. At relative phase two the frontier is

    (1,0,e,(m-1)/2),  e in {0,1}.

The following theorem applies to this incoming-superset tail. It does not
assert that every member of the seed is reached from every actual root.
The reference must remain interior on every processed column, as it does
through `J=i2-2` in the qualifying two-critical valuation-two setting.

**First-hit projection theorem.** Until the first outer normalized value
in `B={-1,0,2m,b}` is reached, existence is exactly the scalar recurrence

    R_2 = {(m-1)/2},
    R_(j+1) = { tau_b(C_j+f*m-rho) : rho in R_j, f in {0,1},
                -1 <= C_j+f*m-rho <= b },                       (1)

where `tau_b` exchanges `-1` and `b` and fixes `0,...,2m`.
An empty frontier in (1) is an empty full raw frontier. A first scalar
boundary hit is an actual raw boundary hit. This theorem makes no claim
that (1) remains exact after that first boundary. Stop there and resume the
complete raw relation if continuation is needed.

At every boundary-free nonempty layer, all values in `R_j` have one common
residue modulo `m`; there are at most two such values. Consequently the
full normalized frontier has at most **16 rows**, uniformly in the base,
on this explicitly restricted prefix. This improves the unrestricted
`8(b+2)` bound on that prefix only. Uniform boundary exclusion and uniform
extinction before J remain open.

## 2. Exact interior edges, including full fibers

The raw row equations use next carries `(A,D,E,F)` and first-addition
digits `u,v`:

    u=x+a-b*A,  v=x+D-b*d,
    low=u+v+e-b*E,  p'=u+v+F-b*f,
    y=p+low,  p=rho-e+f.                                (2)

All digits `p,u,v,low,p'` must lie in `[0,2m]`, and `x` in `[0,4m]`.
They imply

    rho+rho'=y+(b+1)*(E-f).                             (3)

Suppose both `rho` and `t=y-rho` are in `[1,2m-1]`. The normalized inverse
law forces `rho'=t` and `E=f`. A first-carry switch `A!=d` would force
`u-v` to have absolute value at least `2m`. Digit bounds then force
`{u,v}={0,2m}`, and their sum `2m` makes `rho'` equal to either `0` or
`2m`. This contradicts interiority. Hence necessarily

    A=d,  D=(t-a) mod 2,
    x=(t-a-D)/2+b*d+m*f,
    u=(t+a-D)/2+m*f,  v=(t-a+D)/2+m*f.                 (4)

Conversely, (4) is legal for **every** source `(a,d,e)`, for both values
of `f`, and for both values of `F`. Parity holds by the definition of D.
For `1<=t<=2m-1` the unshifted halves in u,v lie in `[0,m]`; adding
`m*f` keeps them in `[0,2m]`. The formula for x lies in `[0,4m]`.
The remaining digits are

    p=rho-e+f,  low=t+e-f,  p'=t-f+F,

all in `[0,2m]`. Thus every interior scalar edge lifts from every source
first-carry pair, and every target first-carry pair produced in (4) has
both values of `e'=f` and the entire legal `F` fiber. This property holds
initially, and induction preserves it. Merging projected paths does not
create spurious existence, since all these fibers are genuinely present.

## 3. A first boundary cannot be a scalar false positive

From any interior source rho and either source first-carry pair `(a,d)`,
set

    A=d, D=a, x=m-a+b*d, u=v=m.                         (5)

The following choices give the four boundary targets. The source e
required in each row is available by Section 2.

| Target rho' | Source e | Source f | Next E | Next F | y-rho |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 | 1 | 0 |
| 2m | 0 | 0 | 0 | 0 | 2m |
| b | 1 | 0 | 1 | 0 | -1 |
| -1 | 0 | 1 | 0 | 1 | b |

Substitution in (2) checks every digit. In particular the exceptional
hits use the same legal midpoint first digits; first-carry restrictions
cannot remove them. The normalized inverse law from the frozen
pulse-memory theorem proves that (1) contains every possible projected
edge. Equations (4)-(5) prove the converse through the first boundary.
After a boundary, e and f need not remain free, which is exactly why the
first-hit qualification is necessary.

## 4. One residue and a two-level occupancy recurrence

On a boundary-free column tau acts as the identity. Consequently

    s_2=(m-1)/2,  s_(j+1)=C_j-s_j mod m.                (6)

Every value is `s_j+h*m`, with `0<=s_j<m`, `h in {0,1}`; when `s_j=0`,
only `h=1` is interior. Two representatives, four first-carry pairs, and
two values of e give the stated bound `2*4*2=16`.

There is also a compact exact transition. Compute integers k,s' by

    C_j-s_j=s'+k*m,  0<=s'<m.

For each occupied h and each output bit f, the pre-exchange target is

    s'+(k+f-h)*m.                                      (7)

Retain arguments in `[-1,b]`, apply tau, and stop if a boundary is
present. Otherwise the new occupied levels are `k+f-h` in `{0,1}`
(with the residue-zero restriction). This is a deterministic recurrence
on a residue and one of three nonempty subsets `{0}`, `{1}`, `{0,1}`.
It removes the first carries from the existence question, but does not
remove the arithmetic problem of controlling the reference-driven C_j.

An unrestricted use of a fixed three-height model would still be wrong:
s_j changes according to (6), and the discrepancy in the frozen
pulse-memory note accumulates reference carry bits. No fixed-height
reset is inferred here.

## 5. Independent checks and large-parameter replay

`tests/test_odd_pulse_scalar.py` compares the first-hit scalar targets
with literal raw columns for every interior source, fixed first-carry
pair, and output in odd bases 3 through 19. It separately checks exact
interior fibers through base 13 and every two-level occupancy transition
through base 31, including boundary detection. These are regression
controls; the all-base proof is Sections 2-4.

`scripts/validate_odd_pulse_scalar.py` independently replays the 26 frozen
prime-power observations `k=1,5,...,101` using **two complete raw rows**.
It decodes the reference from its signed modular coordinate and uses the
frozen independent sum/difference column solver. It imports neither the
scout's reference recurrence nor its normalized inverse routine. At each
layer it compares the entire scalar set, all raw fibers, and the old
projected cardinality, and saves a digest of the complete raw stack set.
The largest base has 1090 bits; there are 14385 processed reference
columns. All 26 tails empty strictly before J, have no hit in any of the
four boundary values, and have at most 16 projected rows.

This new replay upgrades the evidence for these specific tails without
altering the frozen producer-only report. It does not enumerate their
root words or prove root-to-seed equality for these large parameters.
Their arithmetic membership and half-period come from the separately
proved [prime-power family](odd-prime-power-families.md).

```sh
python3 -B -m unittest tests.test_odd_pulse_scalar -v
python3 -B scripts/validate_odd_pulse_scalar.py
```

The result is saved in `results/odd_pulse_scalar_validation.json` with
source hashes and all layer records. Uniform extinction, the third
normalized reset, and an ordinary Lychrel existence theorem are not
asserted by this package.
