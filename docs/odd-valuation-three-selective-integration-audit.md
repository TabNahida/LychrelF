# Integration audit of selective valuation-three extinction

## Result and review boundary

The [standalone continuation](odd-valuation-three-selective-research-continuation.md)
combines three new results. First, an exact mantissa selection gives
infinitely many single-critical valuation-three bases with complete P1
double-predecessor extinction, minimum initial S-entry width2L, and
all-width bound n>=2L+(2L-3)(d-1). Second, a signed potential and unit
gap count give a sharper all-history memory bound and a uniform
O(n^(2/3)) exceptional correction on nonrepeating interior segments.
Third, the complete base-3507 witness and a new affine four-row local
survivor rule out two overly broad extinction targets.

The review roles differ and remain explicit. The exceptional-memory
package has separate mathematical review and a separate direct-input
reconstruction of its changed prefix. The terminal package reads a
frozen independently verified complete frontier and recomputes only its
terminal columns; it also verifies a new explicit affine path. The
mantissa package has an independently supplied arithmetic assessment,
a written new infinitude-to-growth proof, and normalized versus full
raw two-row reconstruction. Those two new implementations share an
author. A separate end-to-end mathematical review of the new composition
and this paper is not recorded at this checkpoint. None of the hashes
or successful scripts is presented as such a review.

These are auxiliary-Q statements, not arbitrary termination or a new
ordinary Lychrel construction. The broader research goal remains active.

## Frozen predecessor

The predecessor was verified before any addition:

    results/higher_valuation_checkpoint_verification.json
    75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7

Its2269 direct non-overview bindings span2255 distinct paths. All are
unchanged. Including its manifest and the two overviews, its inventory
contains2258 files. Only README.md and docs/experiments.md change among
inherited files. Old producers, tests, certificates, proofs, and reports
are not rewritten. The expanded repository is checked through preservation
of that manifest, not its obsolete exact-inventory equality.

## New evidence

| Package | Exact content | Verification boundary |
| --- | --- | --- |
| [Mantissa extinction](odd-valuation-three-mantissa-extinction.md) | Infinite selected subfamily N=7021*2401^k; usable early window; all-width finite-center consequence | Complete integer selection through1000 and four complete raw tail controls; separate-equation checks, with independent end-to-end review still to be recorded |
| [Exceptional history](odd-valuation-three-exceptional-memory.md) | Signed correction floor((j-2)/3), total memory bound, Jacobi order equality, weighted O(n^(2/3)) correction | Complete affine prefix,16 potential inequalities,96 exact recurrences,20 unit controls,5 full-return negative controls; [separate mathematical review](odd-valuation-three-exceptional-memory-review.md) and new direct-input prefix reconstruction |
| [Terminal obstruction](odd-valuation-three-terminal-row-obstruction.md) | Actual triple P1 survivor; fourth-row capacity gaps124/563; unbounded fixed-window four-row survivor |54 affected literal columns, frozen complete128-stack terminal frontier,56 affine path columns and14 stationary reference columns; no historical whole-frontier replay |

The mantissa predicate179N<=1024*(3*4^t)<=181N implies an ordinary
interior window before the first root return. Its margin3N/8 dominates
all-history memoryS=12t+1 because N>16*4^t>=432t+141. The equivalent
mantissa interval[192/181,192/179] is visited infinitely often under
an irrational rotation. This infinitude argument is not a claim that
the finite selection range exhausts the theorem.

The exact selected k in[0,1000] are167,276,398,507,616,738,847,969.
Controls at the first four selections cover15188 normalized columns,
15192 saved projected frontiers, and30376 raw row-columns. The raw
checker starts from all eight seed stacks, retains every legal carry
choice, and has maximum frontier16. The maximum parameter has5707
binary digits. Four mutations are rejected: omitted control, changed
frontier digest, changed first-empty phase, and false universal scope.
No complete enormous stationary root is enumerated.

The author generates references by exact modular-coordinate decoding;
the reconstruction uses raw fixed columns plus the ordinary stationary
class ranges. Omitting those ranges initially admitted a raw-legal dead
branch from A(k=0) into A(k=2m). That implementation shortcut was
corrected and documented before the final reconstruction. No inverse
product branch is removed by that reference-only condition.

The memory package begins with complete raw layer sizes4,4,8 and24
affine edges on m=8t+1,t>=3. Its signed potential permits gap-two
exceptional events; only signed accumulation is bounded. Critical root
membership forces unit coordinates. Jacobi signs at N=13 modulo32
prove equality of the orders of2 and -2. This is why zero can be
excluded from the short-gap congruence, and why the assumption n<L
cannot be removed. Sublinear exceptional correction does not imply
sublinear formal memory or inevitable extinction.

The terminal package uses the frozen full-root witness to refute
universal Pre^2(P1) and Pre^3(P1) emptiness. Its memory at the next
root is-13, and all switches on that saved segment vanish. The complete
four-row frontier has two different coupled branches, with offered
output minima3817/4694 and fourth-row capacities3693/4131. Its new
local path at m=256u+217 survives through boundary11 for every u>=22.
This intersects actual stationary references, but the chosen incoming
stack is only known to lie in the reset superset. Full-root reachability
and a longer complete predecessor are not asserted.

## Inventory and reproduction

The mantissa package contributes five files, the memory package and
its independent review six, and the terminal package three. The paper,
this audit, and the checker give17 new bound files. Including the new
manifest, there are18 additions and2276 total files, or2275 excluding
that manifest. Five certificates and reports directly bind74 source
hashes. The sole new independent mathematical-review report concerns
the exceptional-memory package, not the entire continuation.

The inherited tests remain1254 plus deltas[28,21,14,7]. Historical
suites and producers were not rerun. New focused checks and the selected
complete raw controls ran as described above. Integration reads their
saved reports, exact counts, scope, and source hashes without repeating
those calculations.

```sh
python3 -B scripts/check_valuation_three_selective_checkpoint.py --write
python3 -B scripts/check_valuation_three_selective_checkpoint.py
```

The first command records the new checkpoint; the second verifies it.
They check inherited hashes, exact added inventory, report bindings,
scope, English text, local Markdown links, Python syntax, JSON, and
whitespace. Independent equation replay is available through

```sh
python3 -B scripts/validate_odd_valuation_three_mantissa_extinction.py
python3 -B scripts/review_odd_valuation_three_exceptional_memory.py
python3 -B scripts/verify_odd_valuation_three_terminal_row_obstruction.py
```

Use the checkpoint verifier when checking the frozen state unchanged.
A fresh computation can update its own new report and should be treated
as a new evidence revision. These are exact mathematical and computational
arguments, not proof-assistant formalizations. The next work includes
separate review of the new selected-family composition and control of
general full-root coupled rows, where the lower-row and fixed-window
shortcuts have now been explicitly ruled out.
