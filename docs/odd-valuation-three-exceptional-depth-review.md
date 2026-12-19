# Mathematical review of the base-224691 exception

## 1. What the exception establishes

The [exceptional-depth package](odd-valuation-three-exceptional-depth.md)
has two logically separate results for b=224691:

    Pre^4(P1) is nonempty;
    Pre^5(P1) is empty.

Both use the complete necessary L-pair relation from legal exterior
roots, with terminal carries unrestricted. The first assertion is an
existence statement about one complete radial stack path. The second
is a completeness statement about eliminating an incoming superset.
Neither assertion closes a finite integer center.

I reviewed the producer, its separate-equation checker, its complete
saved local layers, the sparse witness representation, and the scope
argument. The separate-equation checker uses the frozen sum/difference
column engine for complete layer reconstruction, and direct forward
addition for the witness. It imports no new producer. Its report records
36 compared layers,29248 complete stacks, and296616 full-witness
row-columns. This review does not rerun that product checker; an
additional review script independently audits the arithmetic orbit and
every witness row-column by the frozen inverse-column engine.

## 2. Root arithmetic and reset coverage

The parameters are

    m=112345, b=224691, N=449389,
    L=74154, i=74133, R=i-3=74130.

The review script starts the stationary recurrence at (c,d,k)=(0,0,1),
uses the sharp ordinary class bounds, and requires a unique successor.
It separately iterates w -> -2w modulo N from2m+7 and checks the
state-coordinate identity at every step. The first return is L, no
trap is visited, and the only critical state is A(k=m) at index i.
Thus the root is stationary-positive and single-critical. Also
b+5=8*28087 has 2-adic valuation exactly3.

The reset theorem applies at R because no earlier critical site occurs,
and the equal-carry reference there is A(k=(m-9)/8)=A(14042).
The noncritical prefix invariant works for an arbitrary number d of
inverse rows: each row is unchanged at R, every nonoutermost row has
second-low carry1, and the other d+1 carry bits are free. Hence all
complete fifth predecessors lie in the64-element depth-five reset
superset. No assertion that all64 resets are actually reachable is
needed for elimination.

## 3. Full-root fourth-predecessor witness

The unchanged prefix is realized explicitly, not assumed from the
local survivor counts. The first three rows follow the stationary raw
path throughout0<=j<R. The outer row differs only at boundaries R-1
and R. Its final two edges are

    (0,0,1,1,59683) -> (0,0,1,0,105323),
    (0,0,1,0,105323) -> (0,0,0,0,14042).

Their output/input pairs are (165007,165007) and(119366,7021).
For the first edge, the first digits are both165007, the second low
digit is105324, and the next pending digit is105323. For the second,
the first digits are both7021, the second low digit is14043, and the
next pending digit is14042. Every digit lies between0 and b-1.
Adding the old pending digit gives the required output in both cases.

All four exterior states are the permitted root (0,0,1,1,1).
At boundary R the stack is three copies of(0,0,1,1,14042), followed
by(0,0,0,0,14042). This is exactly the initial stack of the saved
24-column local witness. Every input of an inner row equals the
required output of the next row. The two P1 defects occur only at
absolute columns74132 and74133. Concatenating the prefix and tail
therefore supplies all74154 columns of a complete fourth predecessor.

The additional review script checks each of the296616 row-columns
by membership in the frozen inverse-column solver's legal choices.
This is independent of the direct forward equations used by the
package checker. The terminal stack is unrestricted, exactly as the
necessary relation requires. It is not interpreted as a finite center.

## 4. Fifth-predecessor elimination and the universal consequence

The separate-equation checker rebuilds every depth-five layer, starting
from all64 reset stacks and enumerating every target carry combination.
The counts are

    64,960,3904,1120,3840,2624,1920,2560,2176,1664,0.

The final boundary is i+7, whereas the complete root ends at i+21.
Thus every legal complete fifth-predecessor path would have to cross
an empty frontier. This proves Pre^5(P1)=empty in this base without
any finite-center assumption or reachability assumption for the resets.

The [finite-band review](odd-valuation-three-finite-remainder-review.md)
and frozen unbounded theorem establish Pre^4(P1)=empty in every other
stationary-positive single-critical valuation-three base. Emptiness
at depth4 implies emptiness at depth5 by restriction to the final four
edges. Hence Pre^5(P1)=empty throughout this entire class.

In any complete six-edge chain ending at S, the exact interval theorem
restricts the penultimate word to S,P1,P2,P3. If it were P1, its five
incoming edges contradict the new uniform fifth-predecessor exclusion.
If it were P2 or P3, the last two or three incoming edges contradict
the frozen Pre^2(P2)=empty or Pre^3(P3)=empty. Therefore the
penultimate word must be S.

For actual auxiliary trajectories starting with retained width n>=2L,
all six-edge windows supply complete necessary prefixes. A first entry
at time6 or later would contradict the preceding conclusion. Thus
first entry, if it occurs, is at most5. A shorter loss-and-recovery
path can be padded on its initial S side with stationary self-edges;
a longer one contains a final six-edge window. Either would contradict
the same penultimate-S theorem. No loss followed by recovery is possible
in the complete-prefix regime.

Conversely the explicit fourth predecessor followed by the guaranteed
edge P1->S is a complete five-edge chain with penultimate word P1.
It disproves the universal five-edge penultimate-S statement for the
necessary relation. It does not prove that the actual conditional
entry bound5 is attained. Finite-center closure might still improve
that actual bound. No all-width depth or arbitrary termination theorem
is inferred here.

## 5. Reproduction and preservation

The [review script](../scripts/review_odd_valuation_three_exceptional_depth.py)
checks the saved producer/checker source bindings, reviews the exact
scope flags, reconstructs the root independently, and verifies the
complete explicit witness. It records these additional checks in the
[review report](../results/odd_valuation_three_exceptional_depth_review.json).
The package checker's complete-layer comparison is explicitly attributed
to its own report, not represented as another independently authored
full product replay by this review.

```sh
python3 -B scripts/review_odd_valuation_three_exceptional_depth.py
```

The frozen baseline remains2300 direct bindings across2292 distinct
non-overview paths. All reviewed files remain unchanged; only this
review's new artifacts are written. No inherited producer or historical
test suite is rerun. This is a computer-assisted mathematical review,
not a proof-assistant formalization and not an ordinary Lychrel proof.
