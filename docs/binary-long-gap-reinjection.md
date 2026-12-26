# Long waiting gaps force successful binary reinjection

**English** · [简体中文](binary-long-gap-reinjection.zh-CN.md) · [Topic index](topics.md)

## 1. Results and exact scope

Let `PREFIX` be the twenty-operation visible binary prefix, `W=L0 P1`
the waiting map, and `S=L0 R1 Z0 F0` the reset/recovery map. Operations
are executed in written order. All middles retain their specified widths.
Write `E(X)=1 X 0`, `Z(X)=0 X 0`, and let p and z be the respective
maximal removable padding depths.

The following all-width statements hold:

1. Every defined P1 output belongs to `E*(N)`, where N consists of
   words with both endpoints one. The exact P1 image is invariant under
   adding or removing an E pair. Its next L0 operation always succeeds.
2. If a P1 output M completes g waits and S, then, for `g>=3`,

   ```text
   z(W^g S(M)) >= p(M) + max(4, floor(g/2)+2).                 (1)
   ```

3. Every middle `0^10 X 0^10`, including an empty X, completes PREFIX.
   All its high carries are `0^7 1^12 0`. Ten guards are sharp among
   arbitrary finite middles, and even among words in the exact recovery
   image J: nine guards can still fail at prefix phase 18.
4. After a completed visible return with **at least 16 waits**, the
   next PREFIX necessarily succeeds. Its subsequent waiting phase can
   only reset or wait forever; it cannot suffer first-carry failure.
5. If a completed return starts at middle width n, removing all symmetric
   zero padding from its output leaves width **at most n+13**, independently
   of its finite waiting count.

For actual completed returns with g in `{0,1,2}`, the frozen
[backward-padding theorem](binary-backward-padding.md) still supplies
three guards. No improvement for those small gaps is asserted here.
In (1), g=3 gives four guards plus initial E padding; g=4 and g=5
also give four; g>=6 gives `floor(g/2)+2`. The formula is a lower
bound, not an assertion of equality at every g.

The arithmetic is continued after possible palindromes. These statements
do not prove palindrome avoidance, infinitely many completed returns, or
an exclusion of arbitrary-gap completed-return sequences. Waiting forever
and completing infinitely many returns remain different outcomes.

## 2. The P1 endpoint language and why first-carry failure disappears

At width m, put `C=2^m`, `v=x+R_m(x)+1`, and require `v<C`.
Then `P1(x,m)=(C+v,m+1)`. Since v is positive, it has a finite number t
of trailing zeroes. In each of those t low columns, the carry entering
is one. Producing a zero bit requires the opposite input-bit sum to be
one, and the carry remains one. Those same sums occur in the high
columns. The high outgoing carry is zero by the P1 domain condition;
reading inward, each such high column therefore has incoming carry zero
and output digit one. Thus v starts with at least t ones, and C+v starts
with at least t+1 ones while ending with exactly t zeroes. Removing its
t E pairs leaves a word with both endpoints one. This is a finite-word
argument.

The exact partial-operation identity is

```math
P1(E(X))=E(P1(X)), \qquad\text{(2)}
```

with equivalent domains. For an n-bit X of value x, the sum before
P1 on E(X) is

```math
2^{n+1}+2(x+R_n(x)+1),
```

so its nonoverflow condition is exactly `x+R_n(x)+1<2^n`, proving (2).
Conversely, a P1 output ending in zero comes from an input whose
endpoint sum is one. That input, or its reversal, has the form E(X).
P1 is invariant under reversing its input. Equation (2) then shows
that removing one output E pair leaves another P1 image. Repeating
gives the required closure under normalization, not just under padding.

The exact P1 image has a seven-state minimal partial DFA. It uses the
frozen outside-in encoding: symbols 0 through 3 represent low/high bit
pairs, and 4,5,6 represent empty, zero, and one finite centers. E is
symbol 2. The initial DFA state has a symbol-2 self-loop, giving the
same adding/removing identity at the language level. Its intersection
with the complement of `E*(N)` is empty, in a complete eight-state
product. These automata supplement the preceding algebraic argument.

Every positive-width N word has both endpoint bits one, so its sum
with its reversal overflows its current width. E preserves this L0
domain: for an n-bit X,

```math
E(X)+R_{n+2}(E(X))=2^{n+1}+2(x+R_n(x))+1,
```

which is at least `2^(n+2)` exactly when `x+R_n(x)>=2^n`.
Consequently L0 succeeds after every P1 output. A separate exact product
with the Z0 domain checks the same impossibility of first-carry failure.

PREFIX ends in P1, as does every successful wait. Therefore a successful
prefix's waiting phase has only the reset and infinite-wait alternatives.
The [half-rate theorem](binary-waiting-half-rate.md) guarantees that its
normalized finite-state decision procedure eventually detects one of
those outcomes; no empirical waiting cutoff is needed for this statement.

## 3. Four guards after the final three waits

Let `B4` be the regular language of finite words without four zero
guards. The decisive exact inclusion is

```math
P1\,W^3\,S(\text{all finite middles})\ \subseteq\ Z^4(U).
\qquad\text{(3)}
```

Here the initial P1 must be defined. In particular its output can be a
complete prefix output, a later waiting image, or a normalized version
of either, by Section 2.

Invert B4 successively through the reverse operation word

```text
F0 Z0 R1 L0 P1 L0 P1 L0 P1 L0 P1.
```

The reduced DFA sizes are

```text
6, 8, 14, 32, 51, 127, 165, 375, 617, 1029, EMPTY.
```

The largest product NFA has 1132 states and the largest subset
construction has 1155 states. The final inverse P1 is empty. All
operations retain their exact domains and explicit finite-center
equations. The unchanged state cap is 100000.

For completeness, at a pair `(a,z)` with incoming low carry c and
outgoing high carry d, the one-row inverse equations are

```math
2c'+\ell=a+z+c,\qquad h=a+z+d'-2d\in\{0,1\}. \qquad\text{(4)}
```

The high carry d' is enumerated. A growing row emits the buffered high
digit and retains h for the following inward position. At a center
of width t in `{0,1}` and value x, require
`floor((2x+c)/2^t)=d`; keep the low t bits and append the buffer if
the row grows. A resulting two-bit center is encoded as a pair followed
by an empty-center terminator. Thus every accepted inverse path is a
whole finite addition, and every legal addition supplies such a path.
Empty final inverse language proves (3) at every input width.

The P1 hypothesis matters. The finite middle `20031/15` completes three
waits and S with output `105264/20`, having only three zero guards.
It is not a P1 image. In contrast `2563/12=P1(2/11)` completes three
waits and S with output `6240/17`, having exactly four guards. The
four-guard conclusion at g=3 is therefore attained in the stated
P1-image domain. Also `1025/11=P1(0/10)` reaches the same output after
four waits, attaining (1) at g=4.

## 4. Combining the compact suffix proof with half-rate absorption

Let M be a P1 image, with p initial E pairs. For g=3, remove those
p pairs. The residual is still a P1 image by Section 2. The exact
waiting and reset identities preserve the domains and give

```math
W(E(X))=E(W(X)),\qquad S(E(X))=Z(S(X)). \qquad\text{(5)}
```

Apply (3) to the residual and restore the p zero pairs, obtaining p+4.

For g>=4, first execute g-3 waits. The half-rate theorem supplies at
least

```math
q=p+\left\lfloor\frac{g-4}{2}\right\rfloor \qquad\text{(6)}
```

E pairs. This intermediate middle is a P1 image, and remains one after
removing all its E pairs. Its final three waits and S are defined by
(5), and (3) gives four new zero guards. Restoring the removed pairs
gives at least

```math
q+4=p+\lfloor g/2\rfloor+2. \qquad\text{(7)}
```

Together with the separate g=3 case, this proves (1). It is essential
that normalization preserves the P1 image. Half-rate padding alone
would not justify applying the stronger P1-specific suffix theorem
after stripping the absorbed pairs.

## 5. Ten zero guards force the complete prefix

Retain the low and high ten-bit middle blocks `(u,v)`. For any middle
`0^10 X 0^10`, both are zero, and their disjointness holds even when
X is empty. At every prefix step, retain both possible incoming high
block carries c in `{0,1}`. With `B=2^10`,

```math
u'=(u+R_{10}(v)+\alpha)\bmod B,\qquad
s=v+R_{10}(u)+c,\qquad h=\lfloor s/B\rfloor. \qquad\text{(8)}
```

The high block becomes `floor(s/2)` for F, s for Z, `s-B` for L,
and `B/2+floor(s/2)` for P. A domain restriction would fail only if
h is one for Z/P or zero for L. At all twenty phases, **every**
state and **both** c choices have the required carry. The complete
reachable table is:

| Phase | Row | Input boundaries | Possible h | Output boundaries |
| ---: | --- | ---: | --- | ---: |
| 0 | F0 | 1 | 0 | 1 |
| 1 | F0 | 1 | 0 | 1 |
| 2 | Z0 | 1 | 0 | 2 |
| 3 | F0 | 2 | 0 | 3 |
| 4 | F0 | 3 | 0 | 4 |
| 5 | F1 | 4 | 0 | 4 |
| 6 | Z0 | 4 | 0 | 6 |
| 7 | F1 | 6 | 1 | 7 |
| 8 | F1 | 7 | 1 | 9 |
| 9 | F1 | 9 | 1 | 11 |
| 10 | F1 | 11 | 1 | 11 |
| 11 | F1 | 11 | 1 | 11 |
| 12 | L1 | 11 | 1 | 16 |
| 13 | F1 | 16 | 1 | 17 |
| 14 | L1 | 17 | 1 | 24 |
| 15 | F1 | 24 | 1 | 26 |
| 16 | L1 | 26 | 1 | 42 |
| 17 | F0 | 42 | 1 | 35 |
| 18 | L1 | 35 | 1 | 56 |
| 19 | P1 | 56 | 0 | 48 |

Ignoring finite-center correlations here is safe in the needed
direction: this table overapproximates every actual arithmetic path,
and no path in the larger set can fail a domain test. Induction over
the twenty phases therefore proves universal prefix success and the
carry word. No accepting-center inference or existence claim about a
relaxed boundary path is made. The independent validator derives the
same labeled steps from full exterior-plus-middle blocks and ordinary
integer addition, checking both central carry choices individually.

Nine guards are insufficient. Middle `512/21 = 0^9 001 0^9` fails at
phase 18. Even adding exact recovery-image membership does not rescue
that threshold: `32256/25 = 0^9 0111111 0^9` belongs to the frozen
448-state recovery image J and fails at the same phase. The latter is
a witness about J; no completed full-return predecessor is asserted.

## 6. Long-gap reinjection and the output-core width bound

An actual completed return begins its waiting phase at a P1 image.
For g>=16, (1) supplies at least ten zero guards, so Section 5 forces
the next prefix to succeed. Section 2 excludes first-carry failure
after that prefix. The automatic recovery theorem in
[Completed binary returns, Section 4](binary-completed-returns.md#4-exact-core-escape-and-reinjection)
ensures that any actual reset completes its recovery. Hence the next
geometric outcome is either another completed return or a proved infinite wait. This conclusion remains
silent about possible intervening palindromes.

A concrete nonpalindromic completed-return control is

```text
input middle 28047310848 / width 56
16 waits
output middle 123962119018779393257472 / width 88
11 zero guards; the next prefix completes.
```

For the width bound, a return starting at middle width n ends at
width `n+16+g`. At g=0,1,2, subtracting the six guard bits supplied
by the frozen theorem gives widths at most n+10,n+11,n+12.
At g=3, four guards give at most n+11. At g>=4, (1) gives

```math
\begin{aligned}
\text{zero-stripped output width}
&\le n+16+g-2(\lfloor g/2\rfloor+2)\\
&=n+12+(g\bmod2)\le n+13.
\end{aligned}
\qquad\text{(9)}
```

Initial waiting E padding only improves (9). The input width n in this
statement is the complete input middle width, including its zero guards.
It is not a bound by the previous zero-stripped core width and does not
give a finite-state model for arbitrarily many completed returns.

## 7. Investigation routes and limits

Restricting reset sources to normalized endpoint-one words initially
looked promising. The prototype image S(N) had 468 DFA states, but its
arbitrary zero-padding closure reduced to the same 448-state language
as J. Thus this route did not improve the exact recovery restriction.
Imposing the waiting modulo-three invariant before that image also
failed to complete: its L0 and R1 images had 26 and 273 reduced states,
and the Z0 stage reached the unchanged 100000-subset cap with 737
product states. Neither attempt is used in this proof.

Direct universal recovery-padding probes found a larger five-wait,
five-guard backward proof, reaching 24390 reduced states, and a proposed
six-guard extension stopped at the subset cap with 58622 product states.
The selected proof uses the smaller P1-image invariant instead: its
largest reduced language has only 1029 states, and it proves the uniform
formula (1) when combined with half-rate absorption. Those exploratory
larger languages are not certificate dependencies.

Numerical padding experiments did not support a simple completed-return
equivariance under adding four input zero pairs and two waiting loops.
Changing zero padding can change both prefix success and eventual
waiting fate. No monotonicity of the next gap, a uniform bound on all
gaps, or arbitrary-gap return exclusion is inferred from these probes.

## 8. Validation and preservation

The independent validator imports no new producer arithmetic. It checks
the exact P1 image against a separately reconstructed output NFA,
verifies the two empty endpoint/domain products, and checks every
backward NFA/DFA equivalence with finite centers. It replays the complete
ten-bit boundary proof through full exterior integer arithmetic and
rechecks the finite controls directly. Tests corrupt center acceptance,
the E self-loop, boundary transitions, and claimed guards to ensure
unsupported claims are rejected.

```sh
python3 scripts/certify_binary_long_gap_reinjection.py
python3 scripts/validate_binary_long_gap_reinjection.py
python3 -m unittest tests.test_binary_long_gap_reinjection
```

The certificate and validation are
[`binary_long_gap_reinjection_certificate.json.gz`](../results/binary_long_gap_reinjection_certificate.json.gz)
and
[`binary_long_gap_reinjection_validation.json`](../results/binary_long_gap_reinjection_validation.json).
The frozen inverse checkpoint remains at SHA-256
`6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c`.
All 968 non-overview bindings are preserved. This package adds new files
only; earlier proofs and historical observations remain unchanged.
