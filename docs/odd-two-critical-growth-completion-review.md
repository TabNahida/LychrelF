# Independent review of the two-critical all-width growth deduction

## Review conclusion and scope

The [author's proof](odd-two-critical-growth-completion.md) correctly
extends the complete first-pulse extinction premise E to the all-width
bound

    S-depth>=d>=1 => n>=2L+(2L-3)(d-1).

The review finds no blocking mathematical issue. It separately audits
complete language certificates in bases 887, 3327, and 4191, using a
fresh iterative subset traversal and the frozen independent raw-column
and finite-center arithmetic. The [review report](../results/odd_two_critical_growth_completion_validation.json)
records the actual checker result and all source bindings.

The reviewed implication is conditional on E: the complete first-site
incoming superset is empty by relative boundary J-1, with every earlier
history included. This review does not derive E for every base from the
three controls. The separate arithmetic and finite-cover completion is
responsible for establishing that premise throughout the intended class.
There is no assertion of arbitrary auxiliary termination or an ordinary
Lychrel construction.

## 1. The stronger prefix exclusion really precedes the second site

Let the critical sites be i1<i2 and let B=i2-2 be an absolute boundary.
The relative half-period is P=i2-i1=L/2, so the E extinction boundary is

    i1+(P-3)=i2-3=B-1.

For a length-two interval at the second site, its first nonzero height
is at boundary i2-1. Since output column j depends on h_j+h_(j+1),
the first modified output column is i2-2=B. A length-one interval
starts later, and a zero interval never modifies the second site.
Thus every P_(1,ell2), ell2=0,1,2, agrees with the isolated first-site
length-one output on every processed column strictly before B.

The frozen first-site reduction does not start from selected witnesses.
Its noncritical reset places every two-row inverse path in the stated
eight-state superset; four complete columns give the full phase-two
seed. Removing the inner row preserves every possible outer continuation
on the interior segment. E erases the entire superset by B-1, before
any possible second-site change. Consequently

    Pre^2(P_(1,ell2))=empty, ell2=0,1,2,

holds with both roots and all terminal carries free. The implication is
independent of whether any preceding word equals S. Complementation of
a first critical D site preserves the argument.

The other exclusions have the required ordering as well. The first-site
length-two window finishes by i1+5<=B; a modification starting in column
B cannot affect those earlier processed columns. The frozen two-row reset
eliminates P_(0,2). E also supplies the third normalized reset at B,
and the all-normalized length-one seven-column window then eliminates
Pre^3(P_(0,1)). The sole remaining nonstationary interval with a possible
twofold predecessor is therefore P*=P_(0,1).

This is stronger than fourth avoiding-language emptiness. The stronger
statement is indispensable for both stationary padding and the reflected
short-source chain. In particular, terminal parity by itself cannot
eliminate P_(1,1), whose total selected length is even; the newly proved
first-site exclusion removes it before parity is applied.

## 2. Four-edge chains, first entry, and loss followed by recovery

In a complete chain W4->W3->W2->W1->S, the last two edges classify W1
as an interval word. Every nonstationary choice other than P* has no
twofold predecessor, contradicting W3->W2->W1. The choice P* has no
threefold predecessor, contradicting W4->W3->W2->W1. Hence W1=S.
No avoidance restriction was added to W2, W3, or W4.

At initial width at least 2L, every actual map supplies a complete
necessary L-pair edge. Four maps before a purported later first entry
would force an earlier S occurrence. Thus conditional first entry takes
at most three maps.

For loss followed by recovery, choose the first return to S after a
departure. If needed, prepend valid stationary S->S edges to obtain at
least four edges. The final four-edge conclusion says the penultimate
word is S, contradicting the selected first return. This step would not
follow from an avoiding-language theorem alone. Actual widths stay at
least 2L after an S occurrence, so the necessary-path exclusion applies
to the actual trajectory.

## 3. Reflection and all four short-source horizons

For width 2L-1, the central digit z has actual first and second central
digits

    u=2z+a-bd, v=2u+e-bf.

Replacing it by the pair sum 2z with target carries (d,a,f,e,v) gives
both first digits equal to u and both second digits equal to v. These
are legal digits, and the required output pair is v+p. Therefore the
first actual image Y at width 2L has a complete necessary predecessor
X*. This is a necessary embedding only; the proof never assumes X*
has a realizable finite center.

The conditional three-map bound from Y leaves four possible first-entry
times measured from the short source, and each is addressed:

1. At times one or two, Y belongs to Pre(S), using S->S for time one.
   The universal short-boundary lemma excludes an actual width-(2L-1)
   predecessor. Its reflected interval word has even radial digit sum,
   while any actual Q output is odd in an odd base.
2. At time four, reflection supplies four necessary edges ending in S.
   The four-edge conclusion forces an earlier S occurrence.
3. At time three, the chain is X*->Y->Z->S. The nonstationary interval
   Z has a twofold predecessor, so Section 1 forces Z=P*. The full
   terminal identity for every path into P* is

       a_L+d_L=m*(0+1)=1 modulo two.

   However, the actual source Y has exactly 2L digits, so first-addition
   closure requires a_L=d_L. This contradiction uses no selected
   constructive center and no first-carry rigidity assumption.

The residue m=3 modulo four makes m odd. The terminal identity applies
to all complete necessary paths into an interval word, including allowed
first-carry switches. Hence the third horizon is fully excluded.
A smaller initial source must pass through width 2L-1 before acquiring
L pairs because every defined Q map adds exactly one retained digit.
Therefore no initial width below 2L ever acquires S.

## 4. Induction on the original width

Choose any defined iterate of depth d>=1 from initial width n. The
short-source argument gives n>=2L. First entry occurs at some j<=3,
including j=0, and the no-recovery argument ensures S persists until
the chosen iterate. The exact stationary padding identity then permits
stripping S and following actual residual Q maps; a first-addition
overflow in the residual would destroy the outside block and is excluded
by persistence.

The residual initial width is n'=n+j-2L<=n-(2L-3)<n. If d>=2 it
ends at depth d-1. Strong induction gives

    n'>=2L+(2L-3)(d-2),

and the claimed bound follows. The d=1 case is precisely the already
proved width threshold. This argument permits empty centers, time zero,
and all defined iterate times without assuming a lifetime bound for
arbitrary short-center trajectories.

A compatible finite cycle of positive S-block growth returns would
repeat under the same padding identity and produce unbounded S-depth
from one fixed initial width. The bound excludes such cycles, including
mixed block counts. It does not exclude unrelated nonstationary infinite
behavior. The time-zero minimum width follows by legally splitting each
stationary pair sum; no positive-time sharpness claim is required.

## 5. Independent complete-language reconstruction

The checker imports no new author implementation. Its trusted frozen
building blocks are:

* `independent_root` from the independent single-critical depth checker,
  which reconstructs stationary states using the pending-digit recurrence;
* the canonical interning and terminal acceptance operations of
  `CenterAudit`, from the independent finite-entry checker;
* `raw_edges`, which solves first digits from their sum and difference,
  enumerating all carry choices and checking literal digit bounds.

It does not call recursive predecessor, cardinality, union, or subtraction
methods. For every inverse step it constructs the complete NFA subsets
level by level, then interns their deterministic output languages from
the central boundary outward. Counts are evaluated in increasing DAG
node order. This is a separate breadth-by-depth reconstruction, rather
than an import or replay of the author's explicit postorder implementation.
It avoids the Python 3.12 C-recursion limit at L=2220 and L=2796.

All nine interval words are reconstructed directly from the two critical
sites and their alternating height sequences. All eight nonstationary
selections are present. Seven use depth two; P_(0,1) uses depth three.
Both exterior roots and unrestricted terminal carries are retained for
these necessary predecessor languages.

For each short-source horizon t=1,2,3,4, the output language contains
outside S and every possible remaining pair sum and central digit at
width 2L-1+t. Each pullback then uses exact finite-center closure: equal
first and second inward carries at an empty center, or all legal middle
digits at an odd center. Thus the certificate covers complete actual
radial source languages, not necessary-prefix emptiness alone.

Every saved root is compared with the independently reconstructed canonical
root, and every exact word count is compared. The importer verifies
strictly backward node edges, sorted distinct symbols, consistent word
lengths, canonical uniqueness, and reachability of every saved node from
the listed roots. There are 24 necessary interval exclusions, 51 necessary
pullbacks, 12 actual short-source horizons, and 30 finite pullbacks across
the three bases. The certificate has 181033 saved nodes across its records.

Five mutation controls must be rejected: a missing fourth horizon, a
missing first-site length-one selection, a changed stationary symbol,
an incorrect short-source width, and an incorrect complete-language count.
These checks supplement the mathematical review; the finite controls do
not prove the unbounded premise E or the all-base implication by sampling.

## 6. Reproduction and preservation

```sh
python3 -B scripts/validate_odd_two_critical_growth_completion.py
```

The report binds the author's proof and certificate, the independent
checker, this review, and the frozen mathematical and arithmetic sources.
It also checks all thirteen author source bindings. The residual baseline
is `results/residual_pulse_checkpoint_verification.json`, SHA-256
`b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84`.
All 2216 direct non-overview bindings across 2201 paths are preserved.
No inherited file is edited and no historical test suite, raw scan, or
producer entry point is rerun. This is an independent mathematical and
exact arithmetic review, not a proof-assistant formalization.
