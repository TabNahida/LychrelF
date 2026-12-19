# Exact ancestry depth and the noncritical period-four obstruction

## 1. Results

Let Fhat be the broad base-122 center map and U(C)=P[J(C)] the
eight-digit twisted padding, with P=(199,109,129,116). All radial
equalities retain the actual middle digit. Let L be the exact residual
image language from [the one-image theorem](base122-center-images.md).
For every pair of positive integers d,k,

    U^k(C) belongs to Image(Fhat^d)
        iff C belongs to Fhat^(d-1)(L).                     (1)

Every inverse step on either side must satisfy its actual finite
domain. There is no unrestricted central carry cut in this statement.
It follows that a residual center of retained width n satisfies

    U^k(C) in Image(Fhat^d)  =>  d<=n+1,                    (2)

independently of the positive padding count k. More padding cannot
supply arbitrary temporal ancestry to a fixed residual center.

Combining (2) with the frozen complete period-four classification rules
out the four noncritical necessary rays as coordinatewise eventual
period-four limits of any actual finite-seed Q orbit. Such an infinite
Q orbit must eventually carry the critical head A permanently, hence
reduce to the frozen raw-core problem. This does not exclude every
infinite Q or Fhat orbit, or prove that every remaining limit is
stationary. The primitive period-four necessary carry rays still exist.

## 2. Prerequisites and the new backward law

For a retained n-digit value c, write M=122^n and

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h), n+1), 0<=h<M.

The exact conditional padding identity is

    Fhat(U(C))=U(Fhat(C))

whenever the inner map exists. On such padded sources the outer branch
is narrow. The one-image theorem proves that U^k(C) is a literal radial
Fhat image precisely when C is in L, for every k>=1.

The [padding-rank proof](base122-padding-rank.md) establishes three
additional facts:

1. U(C) belongs to L if and only if C does.
2. Every actual Fhat output belongs to L.
3. If X belongs to L and Fhat(X)=U(Y), then X=U(Z), Z belongs to L,
   and Fhat(Z)=Y. The smallest possible source width seven has no
   such realization.

The second fact follows directly from the conditional identity on a
defined step: if C=Fhat(B), then Fhat(U(B))=U(C). The one-image theorem
therefore puts C in L. This uses no converse-domain or surjectivity
assumption.

The third fact is stronger than conditional forward transport. Its
proof intersects every broad forward path emitting P with the exact
inverse-language frontier of its input. Only input P survives. The
remaining terminal carries give the broad inner map. At width seven
the actual middle equations are inconsistent; they cannot be replaced
by arbitrary terminal carries.

For an independent check of that boundary, the complete radial
preimages of the eight-digit target U(empty) are

    ((138,171,6), middle 89), ((138,171,67), middle 28),
    ((199,49,7), middle 28),  ((199,49,67), middle 89).

All four are outside L. These four candidates agree with the separate
forward-column boundary proof. No candidate has the required first
three pairs (199,109,129).

## 3. Induction on the full temporal ancestry depth

For fixed k>=1 define

    L_(d,k)={C : U^k(C) is an actual radial d-fold Fhat image}.

The frozen theorem gives L_(1,k)=L. Suppose d>=2 and take a last
predecessor X in a d-step chain ending at U^k(C). X is itself an
actual image, so X belongs to L. Apply the backward law to

    Fhat(X)=U(U^(k-1)(C)).

It gives X=U(X1), with X1 in L and Fhat(X1)=U^(k-1)(C). Repeating
the same argument k times is legitimate because each stripped source
remains in L. Thus

    X=U^k(Z),             Fhat(Z)=C.

The existing d-1-step history of X proves Z in L_(d-1,k). This gives

    L_(d,k) is contained in Fhat(L_(d-1,k)).

Conversely, if Z belongs to L_(d-1,k) and Fhat(Z)=C, its padded
history reaches U^k(Z) after d-1 maps. One further exact conditional
padding step reaches U^k(C). Therefore

    L_(d,k)=Fhat(L_(d-1,k))=Fhat^(d-1)(L).

This proves both directions of (1), uniformly in d and k. The inverse
automata below are controls of the argument, not a numerical cutoff
substituted for this induction. Since every Fhat map increases retained
width by one and all widths in L are nonnegative, (2) follows.

The equality also supplies a constructive reduction: find an actual
(d-1)-step ancestor Z of C that lies in L, construct a one-step ancestor
of U^k(Z), and transport the subsequent d-1 steps inside its padding.
The total source width is n+8k-d. Membership in L alone only establishes
the first inverse step and cannot replace the repeated ancestry test.

## 4. Quantitative consequences for actual trajectories

Take any actual trajectory from retained initial width m. If its
time-t state, t>=1, has form U^k(C), then C has width m+t-8k. Applying
(2) at depth t gives

    t<=m+t-8k+1,  hence 8k<=m+1.                    (3)

Thus every positive-time state has at most floor((m+1)/8) complete
twisted padding layers. The bound holds at every finite successful
time and along a hypothetical infinite trajectory. It does not bound
the entire trajectory length: a trajectory may remain outside further
U padding while its center keeps changing.

For a return edge Fhat^(8k)(C)=U^k(D), C and D have the same width n.
Even with no image assumption on C, (2) gives n>=8k-1. If C belongs
to L, the sharper rank theorem gives n>=8k and classifies the edge as
consumption of k already present U layers. Iterating a positive growth
cycle would violate (2) for a fixed residual width and unbounded total
half-block count. The rank proof already excludes these cycles directly;
the ancestry calculation provides a second formulation of the obstruction.

## 5. Noncritical coordinatewise period-four limits cannot occur

The frozen [complete period-four analysis](compatible-higher-periods.md)
classifies every noncritical infinite necessary ray as one of four
temporal rotations of

    H_j S_j^infinity,       j=0,1,2,3,

where H_j has 44 pairs,

    S0=S2=P Pbar,        S1=S3=Pbar P,        Pbar=242-P.

For an actual infinite Q orbit that is coordinatewise eventually
period four, that analysis first fixes the critical/noncritical head
alternative after the first 67 positions stabilize. In the noncritical
alternative, stabilization of the first 231 positions forces the exact
44-pair head carries. Deleting those heads produces one fixed finite
center followed forever by the alternating narrow maps G0,G1.

After shifting to phase zero, the exact conjugacy

    x_t=J^(t mod 2)(c_t)

turns these centers into a narrow F orbit. Complementing the odd-phase
tails turns every S_j into S0. For each fixed r, coordinatewise eventual
period four and the classified limiting ray therefore require x_t to
begin with S0^r at all sufficiently large times. The stabilization time
may depend on r; no uniform time is assumed.

Let m be the retained width of the extracted center at its fixed start
time. Since S0^r=U^(2r) radially, choose r with 16r>m+1. Equation (3)
forbids this prefix at every positive time of that center orbit,
contradicting its eventual occurrence. This excludes the noncritical
alternative. The remaining actual coordinatewise period-four case must
eventually carry A permanently and hence obey the existing raw-core
reduction.

Only the frozen finite-prefix extraction and exhaustive necessary-ray
classification are used here. No infinite carry ray is presumed to
close a center. No claim is made that all infinite center orbits would
have a coordinatewise periodic limit, or that the remaining critical
case is impossible. The 808-pair necessary cycle inside the critical
head alternative is not removed by this argument.

## 6. Exact inverse streams and small controls

The direct recognizer composes d copies of the frozen inverse-column
relation. Each copy consumes the first target pair without emitting a
source pair; later columns emit one source pair. A product state
therefore retains this initial delay separately at every layer. At the
end, the actual middle closure of the first layer may emit a last pair
or a middle digit. It is passed through the remaining layers, whose
middle closures are then processed in order. Dropping that flush would
confuse odd and even widths and is not allowed.

A second recognizer uses d-1 ordinary inverse layers followed by the
exact L frontier. It tests the right side of (1) without any padding.
The independent checker enumerates literal high digits in the inverse
columns, uses direct source-middle digit equations, and advances the
product iteratively. It imports the frozen independent column checker,
not the new producer arithmetic. All constructed sources are also
replayed using literal digit additions.

Complete residual controls through width three, for depths one through
four and half-block counts one, two, three, give:

| Image depth d | Width 0 | Width 1 | Width 2 | Width 3 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 122 | 122 |
| 2 | 0 | 1 | 1 | 113 |
| 3 | 0 | 0 | 1 | 1 |
| 4 | 0 | 0 | 0 | 1 |

These controls comprise 360,144 padded residual decisions and 364
constructed ancestry witnesses. A separate exhaustive comparison tests
all 356,244 ordinary radial output targets through width four at depths
one through four against literal images of every possible preceding
radial source. These ordinary targets exercise the delayed middle flush
without using a padded-language theorem as the expected answer.

At maximal possible depth n+1, the sole possible residual is Fhat^n
of the empty center. That orbit exists at widths zero through four and
then fails. Its radial words are empty, middle 112, pair 148,
pair 179 with middle 67, and pairs (117,100). Thus the generic bound
is attained for these widths but is not asserted sharp at all widths.

An initial attempt to determinize the two-layer residual product across
longer free suffixes was stopped before completing the width-four count.
It supplied only the rows at pair counts zero and one, and no complete DFA.
The replacement controls reuse exact frontiers on bounded domains;
the all-depth theorem follows from Section 3's backward-law induction.
No extrapolation from an incomplete product graph is used.

## 7. Reproduction and preservation

```sh
python3 scripts/certify_base122_image_depths.py
python3 scripts/validate_base122_image_depths.py
python3 -m unittest tests.test_base122_image_depths -v
```

The package binds the new padding-rank certificate and its successful
independent validation, plus the frozen image, center-transport and
period-four inputs. The complete old 10,764,699-state period-four graph
is not reconstructed again here; its already validated certificate is
preserved and its phase-tail consequences are checked explicitly.
The predecessor is results/twisted_checkpoint_verification.json,
SHA-256 83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3.
All 3,214 non-overview bindings are preserved. Only new package files
are written; no frozen theorem or validation report is revised.
