# A complete fourth predecessor and an empty fifth predecessor in base 224691

## 1. The exception is a complete-root phenomenon

In base b=224691, put m=112345 and N=4m+9=449389. The stationary
root has L=74154 pairs, is positive, and has exactly one critical site:
critical A at index74133. Its valuation is v2(b+5)=3. For its
length-one interval word P1, the complete necessary predecessor relation
satisfies

    Pre^4(P1) != empty,
    Pre^5(P1)  = empty.

The nonemptiness assertion includes all74154 columns starting at legal
exterior Q roots in all four inverse rows. It is stronger than a survivor
from an arbitrary local reset. The emptiness assertion starts from the
full depth-five reset superset and dies before the root word ends.

These relations have unrestricted terminal carries. The explicit witness
does not impose finite-center closure and therefore is not an actual
chain of finite integers under Q. It supplies no ordinary reverse-and-add
Lychrel number. In particular, the witness alone does not prove that an
actual auxiliary trajectory can first enter S at time five.

The [finite-remainder classification](odd-valuation-three-finite-remainder.md)
isolates this base as the only possible exception to Pre^4(P1)=empty
among all one-critical valuation-three bases. Combining that result with
this witness makes it the unique exception. The fifth-predecessor result
restores a uniform one-critical valuation-three statement:

    Pre^5(P1)=empty in every base in this class.

Indeed every other base already has Pre^4(P1)=empty. Together with
the frozen Pre^2(P2)=empty and Pre^3(P3)=empty, the complete interval
theorem makes the penultimate word of every six-edge chain into S equal
to S. Actual first entry from retained width at least2L is therefore
at most five, conditional on entry, and loss followed by recovery is
impossible. The four-row witness disproves the stronger universal
five-edge complete-chain conclusion. It does not settle whether the
actual conditional bound five can be improved using finite-center closure.

## 2. Discovery and the missing reachability obligation

The adaptive finite-band product stopped448 depth-four reset stacks at
the exterior root21 columns after this critical site. The other three
stopping-root parameters were outside the positivity or one-critical
hypothesis. This parameter passes both conditions, so it cannot be
removed arithmetically.

At first it was only a local survivor: every saved stack might, in
principle, have been unreachable from the actual exterior roots. The
incoming unchanged prefix factors into three rows reading and emitting S
and one outer row reading S with unrestricted input. An exact prefix
propagation through74130 columns gives two reachable states in each
restricted row and four in the outer row. Their Cartesian product is
the complete32-element reset set. That observation suggests a witness,
but the proof below uses a much smaller explicit prefix with two changed
boundary states; it does not rely on the aggregate propagation result.

An early scratch prefix probe accidentally treated a normalized C/B
coordinate as a pending digit and normalized it a second time. It was
discarded. All durable construction and verification use the raw pending
coordinates below, and independently check every column equation.

## 3. The ordinary root, in raw coordinates

Starting at w_0=2m+7=224697, iterate w_(j+1)=-2w_j modulo N.
The first return occurs at L=74154. There is no trap coordinate m+2
or3m+7; the only critical coordinate m+3 or3m+6 occurs at index74133.
The following raw states decode every coordinate in this orbit:

| Coordinate range | Raw state (c,d,e,f,k) |
| --- | --- |
| 1<=w<=m+1 | (1,0,0,1,w-1) |
| m+3<=w<=2m+3 | (1,1,0,0,w-3) |
| 2m+6<=w<=3m+6 | (0,0,1,1,w-2m-6) |
| 3m+8<=w<=4m+8 | (0,1,1,0,w-2m-8) |

Write this stationary state as q_j. Its symbol is

    S_j=b*(1+d_j)-k_j-1-d_(j+1).

The checker reconstructs the entire modular orbit and verifies raw
stationary legality, so neither the period nor the absence of traps is
inferred from a large-base heuristic. The length-one interval changes
only two symbols:

    P1_j=S_j-m for j=74132,74133; P1_j=S_j otherwise.

The reset boundary is R=74130, three boundaries before the critical
site. It has q_R=(0,0,1,1,14042).

## 4. A sparse full-prefix witness

For each of the first three inverse rows, take exactly the stationary
raw path q_0,...,q_R. They read and emit S throughout the prefix.
The outer row also follows that path except at two boundaries:

    outer state at74129 = (0,0,1,0,105323),
    outer state at74130 = (0,0,0,0,14042).

Every outer input equals S_j except at column74129, where it equals
7021. The last two columns are:

| Column | Output | Input | Outer source | Outer target |
| --- | --- | --- | --- | --- |
| 74128 | 165007 | 165007 | (0,0,1,1,59683) | (0,0,1,0,105323) |
| 74129 | 119366 | 7021 | (0,0,1,0,105323) | (0,0,0,0,14042) |

The second input is119366-m. For any row source (a,d,e,f,p),
target (A,D,E,F,p'), and input x, direct forward addition gives

    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p'=u+v+F-bf,
    output=low+p.

For column74128 the first digits are u=v=165007, low=105324,
and target pending is105323. For column74129 the first digits are
u=v=7021, low=14043, and target pending is14042. All are legal
digits, and low+p gives the displayed output. The remaining prefix
columns are stationary columns. All four initial states are
(0,0,1,1,1), one of the two permitted exterior roots.

Thus the exact starting stack of the selected local tail is reached:

    first three rows: (0,0,1,1,14042),
    outer row:        (0,0,0,0,14042).

## 5. The complete24-column tail and the five-row obstruction

The fourth-predecessor certificate saves a literal24-column stack path
from relative boundary -3 through the returned root at boundary21,
including every intermediate raw state and every row input. A direct
forward equation checker verifies all96 row-columns and their coupling.
The selected final stack is

    (1,0,0,0,1),
    (0,1,1,0,56160),
    (1,1,0,0,112235),
    (0,0,0,0,210162).

It is legal with unrestricted terminal carries. The complete four-row
local frontier counts, starting with all32 reset stacks, are

    32,256,800,192,448,288,288,512,928,1568,352,224,
    288,320,64,64,128,256,64,128,64,128,192,384,448.

To test the next depth, start all64 five-row reset stacks and retain
all legal target-bit choices in every row. The complete successive
counts are

    64,960,3904,1120,3840,2624,1920,2560,2176,1664,0.

This product is already empty on reaching relative boundary7, well
before the returned root at21. Because every complete fifth predecessor
must lie in the incoming reset superset, this proves Pre^5(P1)=empty
without needing any prefix reachability or finite-center restriction.
Every layer of both local products is saved in the certificate.

## 6. Verification and preservation

The producer constructs raw edges by solving for twice the input. The
independent checker reconstructs both local products using the frozen
sum-and-difference implementation and compares every complete layer.
For the explicit full-root witness it separately uses the forward
addition equations above, checks the legal exterior roots, the sparse
prefix overrides, and every coupled tail edge. It never imports the new
producer. This separates existence of a particular path from completeness
of the five-row elimination.

The frozen baseline is
`results/valuation_three_uniform_checkpoint_verification.json`, SHA256
`29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee`.
All2300 direct bindings across2292 distinct non-overview paths are
preserved. No inherited producer or historical test suite is rerun.

```sh
python3 -B scripts/certify_odd_valuation_three_exceptional_depth.py
python3 -B scripts/validate_odd_valuation_three_exceptional_depth.py
```

Artifacts: [producer](../scripts/certify_odd_valuation_three_exceptional_depth.py),
[certificate](../results/odd_valuation_three_exceptional_depth_certificate.json.gz),
[independent checker](../scripts/validate_odd_valuation_three_exceptional_depth.py),
and [validation report](../results/odd_valuation_three_exceptional_depth_validation.json).
