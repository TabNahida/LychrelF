# Independent review of the finite valuation-three remainder

## 1. Reviewed statement

The [finite-band package](odd-valuation-three-finite-remainder.md) proves
that, among stationary-positive bases b=2m+1 with one critical site and
v2(b+5)=3, every parameter in

    25 <= m <= 786425,  m = 1 (mod 8)

has empty complete necessary fourth-predecessor relation Pre^4(P1),
except possibly m=112345, b=224691. Here P1 is the length-one critical
interval word, and terminal carries are unrestricted. This review
reconstructs the complete finite calculation from separate column
equations. It does not infer full-root reachability from a surviving
local reset stack.

Together with the frozen unbounded theorem for m>=786433 and the three
tiny arithmetic controls, this is an exhaustive classification of the
possible exception within this valuation and single-critical scope.
There are 98301 parameters in the finite band. The unbounded theorem
and the finite band are adjacent along the progression m=1 modulo8.

## 2. Independent column derivation

Write a raw source as (a,d,e,f,p), a target as (A,D,E,F,p'), and the
required output as y. Let u and v be the first-addition digits. Rather
than solving directly for the input as the producer does, derive

    u+v = y-p-e+bE,
    u-v = a-D+b(d-A).

The first identity follows from y=(u+v+e-bE)+p. The second follows
from u=x+a-bA and v=x+D-bd. Hence

    u = ((u+v)+(u-v))/2,
    v = ((u+v)-(u-v))/2,
    x = u-a+bA,
    low_second = y-p,
    p' = (u+v)+F-bf.

The checker enumerates all sixteen target carry choices. It requires
0<=x<=2b-2 and 0<=p,u,v,low_second,p'<=b-1. All expressions are
integer-affine on a residue m=256u+r. An odd coefficient before division
by two is an error; a nonintegral constant eliminates that carry choice.
Every inequality is intersected with a closed integer domain using exact
integer division. No floating-point computation is used.

The optimized sum-and-difference implementation is checked against the
frozen Fraction-based implementation on the first128 distinct column
calls of every residue case. These are additional differential controls;
the complete product itself is reconstructed by the new equations, not
loaded from either producer or a saved frontier. The checker imports
neither the new producer nor the production inverse-column solver.

## 3. Coverage and the reference path

The domains

    m=256u+r, r=1,9,...,249,
    max(0,ceil((25-r)/256)) <= u <= floor((786425-r)/256)

partition the finite parameter band exactly. The frozen reset theorem
provides32 incoming four-row stacks at relative boundary -3. The first
three second-low carries are1, the fourth is free, and all four
second-high carries are free. All first-addition carry pairs are00.
The pending digit in row (e,f) is (m-9)/8-e+f.

From reference (c,d,k), every possible next high carry D is examined:

    k' = b(1+d)-2k-1+c-2D,
    stationary symbol = b(1+d)-k-1-D.

The last formula equals the producer's r+r', where r=k+d-c and
r'=k'+D-d. A full stationary raw self-column is required in addition
to 0<=k'<=m for D=0 or m<=k'<=2m for D=1. These pending bounds
deliberately overapproximate some sharp ordinary class endpoints. That
does not threaten an emptiness result: every actual ordinary successor
is included, and any additional branch can only delay elimination or
produce an additional exception. The full raw equations further remove
illegal candidates.

At phases -1 and0 the required P1 output is the stationary symbol
minus m. At every other phase it is the stationary symbol. The input
emitted by each inverse row is passed to the next row as its required
output. Every path and every surviving parameter subinterval is retained.

## 4. Why the stopping rules preserve every qualifying root path

After orienting the unique critical site as A, a complete stationary
root word ends at either A(k=1) or its complement D(k=2m-1).
The algorithm stops at both, before trying to eliminate any longer
continuation, and saves every surviving terminal stack. This handles
both possible original critical orientations.

At positive phase, a further equal-carry critical state k=m also stops
the path. If it is a different site on a root cycle, the one-critical
hypothesis fails. If it is the original site again before either root,
the actual ordinary dynamics has completed a deterministic cycle with
no root. Such a path cannot be a complete word from the desired root.
This argument is about actual ordinary paths; extra reference branches
in the safe overapproximation do not remove any actual path.

The checker isolates the exact integer zero set of each stopping affine
expression. Singleton domains are specialized to constant pending
coordinates before state merging. Other intervals merge only when the
entire reference and four-row stack agree, and only overlapping or
adjacent intervals are joined. Thus merging does not combine unrelated
states or fill any parameter gap.

Induction on columns now gives the coverage invariant: every actual
continuation from the reset superset is either still in the reconstructed
layer or is in a recorded stopping class. All unstopped frontiers empty
by relative boundary64. The proof does not require a saved layer digest
to be invertible; it explicitly reconstructs all states and domains and
then computes the digest.

## 5. Complete comparison and arithmetic qualification

The independent reconstruction compares all32 residue cases, every
complete layer's state count, domain count and canonical digest, all
stopping-root stacks, and all later-critical stops. There are12723312
state/domain records across the complete layers. The compact canonical
format is the sorted list [reference,stack,domains], JSON-encoded with
separators `(',', ':')` and then hashed with SHA256.

The four possible stopping parameters are checked by fresh literal
orbits of w -> -2w modulo4m+9, starting at2m+7:

| m | b | Root stop | Saved terminal stacks | Qualification |
| --- | --- | --- | --- | --- |
| 25 | 51 | A at relative9 | 344 | Two critical sites |
| 217 | 435 | D at relative12 | 256 | Trap coordinates present |
| 7633 | 15267 | A at relative21 | 5824 | Trap coordinate present |
| 112345 | 224691 | A at relative21 | 448 | Positive and one critical site |

Every coordinate, trap index and critical index is compared with the
certificate. The same calculation excludes m=1,9,17: the first and
third encounter traps, while m=9 has no critical site. Only112345
remains qualified. The finite calculation alone leaves its complete
fourth-predecessor relation unresolved; the
[exceptional-depth package](odd-valuation-three-exceptional-depth.md)
supplies the additional full-prefix witness and fifth-row elimination.

The checker also rejects altered parameter endpoints, an omitted residue,
altered complete-layer counts or hashes, a removed stopping stack, removal
of the exception, and unsupported reachability or uniform-emptiness flags.
The [validation report](../results/odd_valuation_three_finite_remainder_validation.json)
records the exact reconstructed totals and source hashes.

## 6. Scope, preservation, and reproduction

The result concerns the complete necessary radial predecessor relation.
Finite-center closure, all-width auxiliary termination, and an ordinary
reverse-and-add Lychrel construction are not consequences of this
classification. The work is an exact computer-assisted proof with an
independent equation implementation and mathematical coverage review;
it is not a proof-assistant formalization.

The frozen baseline
`results/valuation_three_uniform_checkpoint_verification.json`, SHA256
`29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee`,
retains2300 direct bindings and2292 distinct non-overview paths before
and after verification. This review adds files only, never reruns an
inherited producer or historical test suite, and leaves both reviewed
producer packages unchanged.

```sh
python3 -B scripts/validate_odd_valuation_three_finite_remainder.py --workers 4
```

The [independent checker](../scripts/validate_odd_valuation_three_finite_remainder.py)
reconstructs the finite products on demand; the saved certificate is
only a comparison target, never a source of reachable states.
