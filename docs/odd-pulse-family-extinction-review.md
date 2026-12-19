# Independent review of the infinite-family pulse-extinction composition

## Verdict and reviewed claim

The composition in [the family extinction theorem](odd-pulse-family-extinction.md)
is valid within its stated scope. For every positive integer k=1 modulo
four, the incoming-superset length-one pulse in base

    b=(1781^k-7)/2

is empty strictly before the second critical reset boundary. The frozen
history reduction therefore proves the third normalized reset, and the
frozen local triple exclusion proves Pre^3(P_(0,1)) is empty. Together
with the earlier interval exclusions, this excludes fourth avoiding
chains in the complete necessary L-pair inverse-prefix relation.

This review checks the written composition, its mathematical constants
and phase conventions, its two-column raw necessity argument, and its
new arithmetic certificate. It imports the already established
unbounded pulse-seed calculation and local 4096-state calculation; it
does not rerun their validators or claim a proof-assistant verification.
No blocking error was found. An editorial artifact in the history-sector
sentence was reported and corrected before the final source check.

The result concerns an infinite family of odd bases. It does not prove
extinction for every qualifying odd base, unrestricted all-width entry,
arbitrary auxiliary-map termination, or ordinary Lychrel existence.

## 1. Arithmetic hypotheses and relative parity

Write

    u=1781^(k-1), N=1781u, m=(N-9)/4,
    L=204u, P=102u, J=P-2.

Here J is relative to the first critical site; the absolute reset boundary
will be denoted B=i2-2. The [frozen arithmetic family](odd-prime-power-families.md)
proves positivity, exact order L, exactly two critical sites, g^P=-1
for g=-2, and a logarithm g^e=3/5 with e=1 modulo four. The seed 1781
is composite, 13*137; the theorem does not treat it as prime.

The absolute critical phases are e-1 and e-1+P modulo L. Both are
even because P=2 modulo four. The two signed-root phases are 0 and P,
also even. Subtracting either critical phase therefore gives even
relative signed-root phases. If the first critical site is D, the
complementation used by the pulse reduction interchanges the signed
roots and preserves this parity conclusion. It is unnecessary to
assume the first site is A before that complementation.

For k=1 modulo four, 1781^k=5 modulo 16, so m=3 modulo four and
v2(b+5)=2. The smallest member has m=443 and b=887; every size
restriction in the imported tail and root-window results is satisfied.

The [critical-root lemma](odd-pulse-critical-root-cocycle.md) supplies
exactly one signed root in the critical half-arc, with

    7<=t<=P-4.

Both its preceding column t-1 and its outgoing root column t are
inside the noncritical tail. Extinction after those columns is at
boundary t+1, which satisfies t+1<=P-3=J-1. No root-window edge crosses
the second critical site, and no terminal closure is imposed.

## 2. Independent reconstruction of the two-column barrier

The raw necessary law is rho'=tau_b(y-rho), where tau_b exchanges -1
and b and fixes the other legal values. This law follows from the
raw second-carry equations and remains necessary after arbitrary
earlier boundary contacts.

At the positive signed root r=1 with even relative phase, the preceding
reference has first carries (1,0) and value m-1. Its next reference is
(0,0,1), followed by (0,1,2m-3). Substitution in the frozen inner-row
output formulas gives precisely

    preceding outputs: {0,m},
    root outputs:      {3m-1,4m-1}.

For any incoming rho in [-1,2m+1], the preceding difference y-rho
cannot exceed m+1. After applying tau_b its legal target is therefore
in [0,m+1] union {2m+1}. The exceptional target -1 is impossible here:
its required difference 2m+1 exceeds m+1.

A target q in [0,m+1] can pass the root column only if
3m-1-q<=2m+1, or q>=m-2. The larger root output cannot rescue a
failure of this inequality. Thus all two-column survivors lie in

    V={m-2,m-1,m,m+1,2m+1}.

This is only a necessary set; no sufficiency of scalar arithmetic or
freedom of the second carries is used. For each actual path the exact
lift supplies an odd h and

    s=2q-2-h*m.

The distances to the odd multiples of m, for the five q in order, are
m-6, m-4, m-2, m, m. For example, the first numerator is 2m-6, whose
nearest odd multiple is m for m>=27. The other four cases follow by
the same direct comparison. Survival consequently requires |s|>=m-6.
Complementation maps q to 2m-q, r to 2m-r, and (s,h) to (-s,-h),
giving the identical bound at the negative root.

## 3. Earlier relaxed raw controls do not refute this barrier

The archived [critical-root controls](../results/odd_pulse_critical_root_cocycle.json)
restart complete legal raw fibers at phase 90 in base 887. That is the
negative root, with m=443 and r=885. The restart deliberately omits the
preceding phase-89 column. The apparent conflict disappears only after
checking that omitted column explicitly.

Complementing the preceding alphabet gives {1329,1772}. Its root-layer
targets are necessarily in

    [442,886] union {-1}.

The root alphabet is {1,444}. The complete two-column survivor set is
contained in {442,443,444,445,-1}.

| Restart memory | Restart scalar values | Values permitted by the preceding-column necessary set | Root-column continuation from those values |
| ---: | --- | --- | --- |
| 9, the exact formal memory | {225,668} | {668} | None |
| -71, the substituted memory | {185,628} | {628} | None |

In the first row, 225 can continue locally with output 444, but cannot
be reached through the preceding column. The remaining 668 cannot
continue: even the larger root output gives 444-668=-224<-1. In the
second row, 185 can continue locally, but is again excluded by the
preceding column; the remaining 628 gives 444-628=-184<-1.

Thus the raw phase-90 restarts are valid negative controls for a
root-only argument. They do not meet the two-column history requirement
of the new theorem. Their previously observed continuations are not
discarded or reinterpreted as invalid raw calculations. This distinction
also shows why the family proof does not require the exact quotient
digit count: the preceding-column occupancy restriction adds information
that those restarts omitted.

## 4. Exceptional histories and the exact uniform margin

The [lifted memory](odd-pulse-lifted-memory.md) assigns every actual
seed path odd s,h with 2rho=2r+s+h*m, initialized at s_2=1. With the
formal memory s_t^0 and signed switch correction Z_t, the new cocycle
argument gives

    s_t=s_t^0+4Z_t,
    |s_t^0|<=2t-3, |Z_t|<=floor((t-2)/3).

The correction estimate is pathwise. It does not presuppose that the
formal memory equals actual memory after a switch. The omitted inner
output 2m forbids consecutive exceptions; the stronger signed estimate
uses the low second carry and the eight-state potential. Independent
substitution checked all sixteen potential inequalities. Ordinary
boundary contacts remain allowed throughout the argument.

Put F(t)=2t-3+4*floor((t-2)/3). It is increasing on integer phases.
The latest permitted root phase yields exactly

    F(P-4)=2*(102u-4)-3+4*((102u-6)/3)=340u-19.

There is no unresolved floor term because 102u-6 is divisible by
three. The root survival threshold exceeds this by

    (m-6)-F(P-4)
      =(1781u-33)/4-(340u-19)
      =(421u+43)/4 >=116.

Therefore every path has |s_t|<m-6 at the compulsory even root visit.
Section 2 excludes any successor after that root column. This proves
emptiness by t+1<=J-1 for all permitted k, without enumerating a root
word, evaluating its discrete logarithm, or extrapolating finite tails.

## 5. Reset and fourth-chain implications

The [frozen history reduction](odd-pulse-memory.md), Section 2, concerns
the word emitted by row zero of a depth-three stationary-prefix stack.
Before B=i2-2 it is either S, the isolated first-site length-one pulse,
or the isolated first-site length-two pulse. This classification is
not asserted for the word emitted by row one.

In the S sector the existing two-row reset applies to rows one and
two, giving the third-row normalized reset. The length-two sector is
already excluded by the first-site local window. The length-one sector
maps into the complete certified pulse seed; inner-row deletion is exact
for that superset. Section 4 empties the entire superset before B.
Containment of actual incoming histories in the seed is sufficient;
no equality with the root-reachable seed is needed.

It follows that all three normalized values at B equal r_B. The word
P_(0,1) equals S in every earlier processed column, so the same reset
applies to any proposed depth-three inverse of P_(0,1). After orienting
the second critical site to A, all values equal R=(7m+3)/4. The
[frozen reset theorem](odd-two-critical-reset.md), Section 4, excludes
all 4096 triples of raw rows with those normalized values and arbitrary
carry bits through its seven-column length-one window. Consequently
Pre^3(P_(0,1)) is empty. The frozen exclusions of every other
nonstationary interval selection then exclude the remaining fourth
avoiding chains. No stronger first-carry alignment is introduced.

## 6. Certificate checks and source snapshot

The new certificate generator was inspected separately from the written
proof. Its rational coefficient calculation agrees with Section 4.
Independent read-only arithmetic recomputed its nineteen archived
criterion evaluations: four pass the whole-half-arc sufficient bound,
and eleven pass the visit-specific sufficient bound. Parity is required
in both tests. These counts are finite applications of the theorem's
criterion, not evidence extrapolated to all exponents.

Additional direct substitutions checked the five root distances at
m=27,443,999, the endpoint formulas at k=1,5,9,13, and the two omitted
predecessor-column controls in Section 3. They supplement the algebra
above. No old raw scan or unchanged validator was rerun. All nine source
bindings in the new family report matched the live files when reviewed.

The reviewed SHA-256 snapshot is:

| File | SHA-256 |
| --- | --- |
| `docs/odd-pulse-family-extinction.md` | `cdcebbf99d90296f3dcbd3fb9e2506d0a1ce778dbbdea1b6b4075c6c301cefaf` |
| `scripts/certify_odd_pulse_family_extinction.py` | `28c75e057c9c8d6c0e5d6e2eb0bd287d4a62595795859063143f916c1d41fa15` |
| `results/odd_pulse_family_extinction.json` | `4ee14c5c70408cbbe8d102bf8d848c73345d7c6dddd6b07339e8c11ea9974ff0` |

This review creates only this new document. It does not alter the frozen
prerequisite proofs, their certificates, or the earlier negative controls.
