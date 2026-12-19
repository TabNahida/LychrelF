# Three-width cycle bands and exclusion of primitive period six

## 1. Current result and remaining classification problem

Every normalized infinite binary waiting orbit is eventually periodic by
the [half-rate theorem](binary-waiting-half-rate.md). The next question is
whether every eventual cycle has period two. This note proves two useful
restrictions and one new exact exclusion:

* Every cycle of minimum middle width `m` stays within widths
  `m,m+1,m+2` and absorbs only zero or one E pair at each step.
* Its primitive period is at most
  `2(2^(m-1)+(-1)^m)/3`.
* **There is no primitive normalized binary waiting cycle of period six,
  at any middle width.** The complete six-core-step return language equals
  the already known two-core-step return language.

The frozen longer-core analysis already excludes primitive waiting period
four. Every normalized period is even. Therefore any remaining primitive
period greater than two is at least **eight**. The earlier complete audit
of initial middle widths through twelve also implies that any such cycle
has minimum middle width at least **thirteen**. At minimum width thirteen,
the new period bound is 2730; larger minimum widths have larger bounds.

The universal period-two classification remains open in this repository.
The result is about the partial waiting map at `K_w`, `w>=3`, rather than
arbitrary binary reverse-and-add trajectories. It supplies no new ordinary
Lychrel family or decimal existence result.

## 2. The three-width band

Write `W` for one actual waiting pair, `E(X)=1 X 0`, and `N` for stripping
all E pairs. The frozen padding identity commutes with W and preserves
its domain. A normalized cycle of length `P` absorbs a total of `P/2`
pairs because one wait adds one bit and each absorbed pair removes two.
Thus P is even.

Choose a minimum-width phase `X_0` of a cycle and put `m=width(X_0)`.
The half-rate theorem applied from that phase gives

\[
\operatorname{width}(X_j)\le
\begin{cases}
m+1,&j\text{ odd},\\
m+2,&j>0\text{ even}.
\end{cases}                                                   \tag{1}
\]

All cycle widths are at least m. If step j absorbs `a_j` pairs, its
width changes by `1-2a_j`. A value `a_j>=2` would drop the width by at
least three, impossible inside the band (1). Hence every `a_j` is zero
or one. Relative to m, the width walks on the three levels `0,1,2`,
moving up for zero absorption and down for one absorption.

Every first-return excursion from level zero has absorption word

\[
01\quad\text{or}\quad 00(10)^r11,\qquad r\ge0.                 \tag{2}
\]

Indeed, after the first upward step a return can happen immediately.
Otherwise the path reaches level two; it can only alternate between
levels two and one before its final descent to zero. A full cyclic
absorption itinerary is a concatenation of these excursions, up to a
cyclic shift. Equation (2) is a necessary restriction for every period,
not an assertion that every listed itinerary is arithmetically realizable.

## 3. Checksum counts and the period bound

Every normalized waiting image begins and ends with one. Its core after
removing the leading one has width `n-1`. The frozen arbitrary-period
[core checksum](core-period-congruences.md) therefore implies that every
cycle middle of width n has

\[
M\equiv2^n\pmod3.                                           \tag{3}
\]

For completeness, the core residue is `(-1)^(n-1)`. Adding its leading
one contributes `2^(n-1)`, so the resulting residue is
`2(-1)^(n-1)=(-1)^n=2^n (mod 3)`.

The one-bit candidate `1` fails (3), as does the only endpoint-one
two-bit word `11`. Thus every cycle has minimum width at least three.
For `n>=2`, write

\[
M=2^{n-1}+2u+1,\qquad 0\le u<2^{n-2}.
\]

Equation (3) becomes `u=(-1)^n+1 (mod 3)`: residue two for even n,
residue zero for odd n. Counting this progression exactly gives

\[
C_n=\frac{2^{n-2}-(-1)^n}{3}.                               \tag{4}
\]

In a cycle based at minimum width m, every odd-time phase has width
exactly `m+1`, by (1) and width parity. Distinct phases in a primitive
cycle are distinct words. Exactly half the P phases therefore occupy
distinct members of this `C_(m+1)`-element candidate set, proving

\[
\boxed{P\le2C_{m+1}=\frac{2(2^{m-1}+(-1)^m)}3.}             \tag{5}
\]

This is a necessary upper bound, not a claim that every checksum candidate
survives or that the bound is attained. For example, minimum width three
already forces period two. The frozen finite-width audit is stronger for
the specific small minimum widths it completely classified.

## 4. An equivalent fixed-width dynamical problem

There is a useful reduction that avoids width changes when studying a
cycle. Define the partial map

\[
T_q(X)=E^{-1}(W^2(X)),\qquad |X|=q,                         \tag{6}
\]

requiring both waits and one removable E pair. Its output has width q.
In integer coordinates, if `Y=W^2(X)` has width `q+2`, then

\[
T_q(X)=\frac{Y-2^{q+1}}2.
\]

Choose the even phases of a normalized cycle starting at minimum width m.
Their widths are m or `m+2`. Represent a width-m phase by padding it once,
and leave a width-`m+2` phase unchanged. All represented states now have
the common width `q=m+2`. If the represented states are Z and Z', two
raw waits satisfy `W^2(Z)=E(Z')`, by padding commutation and width balance.
Thus they form a T_q cycle. The representation is injective: a padded
minimum-width word has one E pair, whereas a normalized maximum-width
word has none. A primitive W cycle of period `2r` gives a primitive T_q
cycle of period r.

Conversely, a primitive T_q cycle supplies defined waits indefinitely.
Normalization is injective among fixed-width representatives of the same
parity: a given normalized word has at most one E-padded representative
of width q. Intermediate single-wait phases have the opposite width parity.
Consequently a primitive T_q cycle of period r yields a primitive
normalized W cycle of period `2r`.

The unresolved period-two question is therefore equivalent to asking
whether every finite-width T_q cycle is a fixed point. This equivalence
is structural; it neither claims T_q is monotone nor assumes its
intermediate phases have constant normalized width.

## 5. Exact six-step return language

For a core x of fixed width ell, let

\[
z=x+2R_\ell(x)+1-2^\ell,\qquad
F(x)=z+R_{\ell+1}(z)+1,                                   \tag{7}
\]

with both z and F fitting width `ell+1`. The established conjugacy is
`W(1X)=1F(X)`. Padding commutes with F, with equivalent definedness.
Every normalized six-wait return is therefore represented by

\[
F^6(X)=E^3(X).                                             \tag{8}
\]

The existing [long-core transducer](long-core-returns.md) recognizes (8)
for all finite widths. It uses six core layers, retaining both additions
per layer, all carries, the shifted high digits, and the three-pair target
delay. Its input-width-independent state space is exhausted under the
unchanged 100,000-state and 30-second graph-expansion caps:

| Exact object | Count |
| --- | ---: |
| Reachable six-layer states | 56,445 |
| Labeled edges | 62,743 |
| Directly covered short inputs, widths zero through four | 31 |
| Long-graph/short-graph subset product states | 56,841 |
| Product edges | 64,439 |
| Accepted-center implications checked in the product | 30 |
| Largest matching short-carry subset | 3 |
| Language-difference witnesses | 0 |

The generator's short-word filter evaluates eight of the 31 short inputs
and excludes 23 by the frozen congruence theorem. The new independent
checker instead replays **all 31** directly, so no short-width exception
depends solely on that filter.

### Carry and finite-center integrity

Each long-graph inward edge implements the frozen column equations

\[
z_l=a_j+h_j+c_l-2c'_l,\quad z_h=a_j+h_j+c'_h-2c_h,
\]
\[
a_{j+1}=z_l+z_h+d_l-2d'_l,\quad
H'_{j+1}=z_l+z_h+d'_h-2d_h.                               \tag{9}
\]

Every displayed digit must be binary. The high carries are independently
chosen and the low carries are determined by ordinary column addition.
The growing widths leave a finite center triangle. Its carry equalities,
duplicated even-center input digit, and shifted target queues are checked
exactly as derived in the frozen long-core proof. Omitting that triangle
would leave only a boundary relaxation and would not prove (8).

The independent checker solves edges backward from the final layer,
recovering preceding digit sums and carries. It reconstructs every one
of the 56,445 transition sets, all odd centers, and every even-center edge,
then checks complete reachability and all 32 saved arithmetic witnesses.
It imports the frozen independent checker, not the new producer or the
long-graph generator.

### All-width inclusion in the two-step language

Pair each reachable six-layer state with the full subset of two-layer
states that have read the same initial low digit and the same subsequent
low/high digit labels. A long edge advances this subset through every
matching short edge; it never chooses just one favorable carry path.
Whenever a long odd center accepts, some short odd center must accept.
Whenever a long even-center edge accepts, some matching short
even-center edge must accept. The complete product has no violation.

The product covers all widths at least five, including both center
parities; the 31 shorter words are checked directly. Hence every defined
solution of (8) satisfies `F^2(X)=E(X)`. The reverse inclusion follows
algebraically by iterating `F^2(X)=E(X)` three times and commuting padding.
Therefore

\[
\boxed{\{X:F^6(X)=E^3(X)\}=\{X:F^2(X)=E(X)\}.             \tag{10}
\]

Equation (10) excludes primitive normalized waiting period six. The
positive return witnesses are instances of existing two-cycles; their
presence in the long graph is expected and is not a new period-six family.

## 6. Failed shortcuts and what remains

The fixed-width map T_q is neither globally numerically increasing nor
decreasing. Exact controls give `T_4(9)=13` and `T_5(21)=17`.
It is not an idempotent projection: `T_9(297)=389` and `T_9(389)=461`.
All necessary waiting domains and the removed E pair are checked by full
integer arithmetic. Thus these shortcuts cannot establish that every
T_q cycle is fixed. The examples do not disprove a more selective
potential function or eventual convergence argument.

The new graph is a fixed-period all-width theorem, not a proof at every
period. The three-width band and excursion language (2) still permit
arbitrarily long symbolic closed walks. A complete resolution would need
an invariant forcing the fixed-width T_q dynamics to settle, or a uniform
exclusion of every longer excursion composition. Simply observing only
two-cycles in a larger numerical range would not provide that argument.

No initial-width trajectory scan was enlarged. The finite arithmetic
controls cover all 511 cores of widths zero through eight, comparing
two-step and six-step returns, and compare every long-graph acceptance
at widths five through eight against independent digit arithmetic.
These controls supplement the complete all-width graph and product.

The source maps pin the inverse checkpoint and preserve all 968
non-overview bindings. Only new files are added.

```bash
python3 scripts/certify_binary_waiting_periods.py
python3 scripts/validate_binary_waiting_periods.py
python3 -m unittest tests.test_binary_waiting_periods -v
```

The artifacts are `results/binary_waiting_periods_certificate.json.gz`
and `results/binary_waiting_periods_validation.json`.
