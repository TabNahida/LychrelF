# Three zero guards force the binary prefix carry

**English** · [简体中文](binary-zero-guard-prefix.zh-CN.md) · [Topic index](topics.md)

## 1. The all-width result

Consider the exact width-seven visible binary prefix defined in
[`binary_completed_returns.py`](../lychrelf/binary_completed_returns.py).
Its twenty middle operations, with phases numbered **zero through nineteen**, are

```text
F0 F0 Z0 F0 F0 F1 Z0 F1 F1 F1 F1 F1 L1 F1 L1 F1 L1 F0 L1 P1.
```

**Theorem.** Let `W` be any finite binary word, including the empty word
and words with leading zeroes. Start this prefix with middle `000 W 000`.
If its operations through phase 16 succeed, its high middle carry at
phase 17 is one. In particular, every complete successful prefix from
this guarded middle has carry 17 equal to one.

The first seven operations always succeed and have high carry zero.
The proof requires no palindrome condition. The three symmetric zero
guards are sharp for this statement: middle 44 at width 11 is
`00000101100`, has two symmetric zero guards, completes the prefix,
and has carry 17 equal to zero.

The theorem resolves the zero-guard carry conjecture left open in the
[reinjection structure package](binary-reinjection-structure.md).
That earlier package is frozen and records the state of knowledge at
its own checkpoint. The present package does **not** assert that every
completed return supplies three guards, or construct an orbit with
infinitely many completed returns. Those are separate questions.

The proof is an algebraic reduction followed by a complete exact finite
automaton calculation. It applies to every finite width; the separately
recorded finite arithmetic controls are validation of the implementation,
not the basis for extrapolation to larger inputs.

## 2. Fixed widths and elementary operations

Let `R_n(x)` reverse exactly `n` binary digits, retaining leading zeroes.
For `n=0`, its only input and output are zero. Set

```math
C_n(x)=2^n-1-x,\qquad
A(x,n)=(x+R_n(x),n+1).
\qquad\text{(1)}
```

The natural sum `A` always increases the recorded width, even when its
high digit is zero. Write `F0=A`, and define the other prefix operations
at input width `n` by

```math
\begin{array}{c|c|c|c}
\text{operation}&\text{output value}&\text{output width}&\text{domain}\\
F1&x+R_n(x)+1&n+1&\text{all inputs}\\
Z0&x+R_n(x)&n&x+R_n(x)<2^n\\
L1&x+R_n(x)+1-2^n&n&x+R_n(x)+1\ge2^n\\
P1&2^n+x+R_n(x)+1&n+1&x+R_n(x)+1<2^n.
\end{array}
\qquad\text{(2)}
```

The high carry of a phase with low incoming carry `alpha` is
`floor((x+R_n(x)+alpha)/2^n)`. Fixed width is essential throughout:
minimal-length binary representations do not define these operations.

Two reversal identities used below follow directly from digit positions:

```math
R_{n+2r}(2^r x)=2^r R_n(x),\qquad
R_{n+r+s}(2^r x)=2^s R_n(x).
\qquad\text{(3)}
```

The second formula views the word as `s` leading zeroes, an `n`-bit
word, and `r` trailing zeroes. The first is its symmetric special case.

## 3. The first seven phases have a rigid shape

Let `W` have value `w_0` and width `w`. Its guarded middle is `8w_0` at
width `w+6`. Define the following successive interior words, always
with their stated widths:

```math
\begin{aligned}
(B,w+2)&=A^2(w_0,w),\\
D&=B+R_{w+2}(B) &&\text{at width }w+3,\\
E&=2D+R_{w+3}(D) &&\text{at width }w+5,\\
F&=E+R_{w+5}(E) &&\text{at width }w+6,\\
G&=F+R_{w+6}(F) &&\text{at width }w+7,\\
H&=G+R_{w+7}(G) &&\text{at width }w+8.
\end{aligned}
\qquad\text{(4)}
```

The first two `F0` operations commute with the three symmetric zero
guards by (3), giving `8B` at width `w+8`. Phase 2 is `Z0`, so it gives
`8D` at the same width. This word now has only two leading padding
zeroes when `D` uses its full stated width. Thus

```math
R_{w+8}(8D)=4R_{w+3}(D).
\qquad\text{(5)}
```

Phase 3 gives `4E` at width `w+9`, where
`E<3*2^(w+3)<2^(w+5)`. At this point the two zero guards are symmetric
again. Phase 4 gives `4F` at width `w+10`, and phase 5, the first `F1`,
gives `4G+1` at width `w+11`. Finally,

```math
R_{w+11}(4G+1)=2^{w+10}+4R_{w+7}(G),
\qquad\text{(6)}
```

so phase 6 gives

```math
M_7=2^{w+10}+4H+1
\quad\text{at width }m=w+11.
\qquad\text{(7)}
```

The word in (7) is exactly **`1 H 01`**. Each of the first six raw
sums is strictly less than the input width's modulus, by the bounds
implicit in (4). For the seventh sum, `H<2^(w+8)` implies
`2^(w+10)+4H+1<2^(w+11)`. Hence all seven high carries are zero, and
both `Z0` domain conditions hold. These bounds also cover `w=0`.

## 4. Complement conjugacy and the endpoint invariant

For any `n`-bit word `D`, reversal commutes with complement. Therefore

```math
C_{n+1}\bigl(F1(C_n(D))\bigr)=D+R_n(D).
\qquad\text{(8)}
```

Thus complement conjugates `F1` to `F0`. Similarly,

```math
C_n\bigl(L1(C_n(D))\bigr)=D+R_n(D),
\qquad\text{(9)}
```

and the domain of the left side is exactly `D+R_n(D)<2^n`, the domain
of `Z0`. Equation (9) is an equality of partial operations, including
their domains.

The complement of (7) is `0 complement(H) 10`. Put

```math
X=\mathrm{complement}(H)\,1,
\qquad \ell=m-2=w+9.
\qquad\text{(10)}
```

Here concatenation with the final `1` is a word operation: `X` has
width `ell`, is odd, and `C_m(M_7)=2X` has one zero on each side.
Write `X_i=A^i(X)` with width `ell+i`.

Phases 7 through 11 are five `F1` operations. By (8) and symmetric
padding, their complement-side outputs are `2X_i`, each with one
zero on each side. Phase 12 is `L1`. Its complement-side sum is
`2X_6`, which is less than `2^(ell+7)`, the current modulus.
It therefore succeeds automatically. Its output width remains
`ell+7`, so the complement immediately before phase 13 is

```math
D_{13}=2X_6
\quad\text{at width }\mathrm{width}(X_6)+1.
\qquad\text{(11)}
```

Unlike the preceding symmetric padding, (11) is simply `X_6`
followed by one zero.

**Endpoint invariant.** If a positive-width word has at least one
endpoint digit equal to one, then so does its image under `A`.
To prove this, let the sum of its endpoint digits be `s`. If `s=1`,
the new low digit is one. If `s=2`, the high addition column has
carry one, so the new high digit is one. These are all possibilities
under the hypothesis. For a one-bit word the two endpoint positions
coincide; its only eligible value is one, for which `s=2` and the
same conclusion holds.

Since `X` is odd, the word

```math
Z=X_4
\qquad\text{(12)}
```

has positive width and endpoints not both zero. Equation (11) can be
constructed from `Z` by two `F0` operations followed by `append0`.
No other property of `Z` will be needed, which safely enlarges the
class of possible inputs for the obstruction below.

## 5. A carry-zero attempt becomes a short forbidden word

On the complement side, the original phases 13 through 16 become
`F0 Z0 F0 Z0` by (8)--(9). After they succeed, let the complement be
`D` at width `n`, and put `S=D+R_n(D)`. The original phase 17 is
`F0`; its raw sum is

```math
2^{n+1}-2-S.
\qquad\text{(13)}
```

It has high carry zero precisely when

```math
2^{n+1}-2-S<2^n
\iff S\ge2^n-1
\iff S+1\ge2^n.
\qquad\text{(14)}
```

The final inequality is exactly the domain of `L1` on the complement
side. Thus a carry-zero counterexample would realize the following
partial word from the endpoint-qualified word `Z`:

```text
F0 F0 append0 F0 Z0 F0 Z0 L1.
```

The final `L1` is used as a domain test; the argument does not assert
that its output is the complement of the original phase-17 output.
The reduction needs only the equivalence (14).

**Finite-word obstruction.** No positive-width binary word with at
least one nonzero endpoint realizes this reduced word.

The next two sections prove this obstruction by an exact closed
automaton. Together with (4)--(14), it proves the theorem in Section 1.

## 6. Exact radial states, including append-zero

Number the eight reduced operations `0,...,7`. Its growing addition
phases are `G={0,1,3,5}`. The append operation is phase 2. All addition
low incoming carries are zero except the final `L1`, whose incoming
carry is one. The two `Z0` high carries are zero, and the final `L1`
high carry is one. Each of the four `F0` high carries can be zero or one.

Peel input bit pairs from the two ends toward the center. A radial
state `(c,d,k,l)` records eight-bit vectors `c,d,k` and one bit `l`:

- `c_t` is the carry entering the next low column at temporal phase `t`.
- `d_t` is the carry leaving the next high column toward the exterior.
- `k_t`, for `t` in `G`, is the already prescribed high output digit
  introduced by the previous radial row's width shift.
- `l` remembers the previous row's low input digit at append phase 2.

Bits at phase 2 in `c,d,k` and non-growing bits of `k` are zero and unused.
There are sixteen initial states:

```math
c=128,\quad d=128+\sum_{t\in G}h_t2^t,\quad
k=\sum_{t\in G}h_t2^t,\quad l=0,
\qquad h_t\in\{0,1\}.
\qquad\text{(15)}
```

At each radial row choose its input low/high digits `(a_0,z_0)`.
For an addition phase choose inward high carry `q_t` in `{0,1}` and
enforce the ordinary column equations

```math
\begin{aligned}
a_{t+1}&=(a_t+z_t+c_t)\bmod2,\\
c'_t&=\lfloor(a_t+z_t+c_t)/2\rfloor,\\
y_t&=a_t+z_t+q_t-2d_t\in\{0,1\},\\
d'_t&=q_t,\\
z_{t+1}&=\begin{cases}k_t,&t\in G,\\y_t,&t\notin G,\end{cases}\\
k'_t&=\begin{cases}y_t,&t\in G,\\0,&t\notin G.\end{cases}
\end{aligned}
\qquad\text{(16)}
```

At phase 2, appending a zero shifts low digits by one place while
preserving the high digits' distances from the high end. Its rule is

```math
a_3=l,\qquad z_3=z_2,\qquad l'=a_2.
\qquad\text{(17)}
```

The last output pair is free: there is no temporal cycle condition.
All choices satisfying (16)--(17) are retained. The first input row
must be one of `(0,1),(1,0),(1,1)` to enforce the endpoint condition;
later rows may use all four pairs.

After `floor(input_width/2)` rows, the remaining input center is
empty or one bit. If its current value and width are `(x,r)`, each
addition phase computes

```math
T=x+R_r(x)+c_t,
\quad \lfloor T/2^r\rfloor=d_t,
\quad x'=(T\bmod2^r)+\boldsymbol{1}_{t\in G}k_t2^r,
\quad r'=r+\boldsymbol{1}_{t\in G}.
\qquad\text{(18)}
```

Failure of the carry equality rejects the center. At the append phase,
the center instead updates as

```math
x'=2x+l,\qquad r'=r+1.
\qquad\text{(19)}
```

The digit `l` is the next appended low digit already supplied by the
peeled exterior. For an empty center, (18) explicitly requires
`c_t=d_t`; (19) makes a one-bit center containing `l`.
The center grows by only five bits over the whole reduced word.

**Exactness.** Actual finite arithmetic supplies a radial path and
a passing center by ordinary column addition and the literal append
operation. Conversely, given such a path and passing center, (16)
checks every peeled addition column and (18) checks every central
column, with equality of their carry interfaces. Equations (17) and
(19) join the append operation's exterior and center digits. Inducting
over the temporal phases reconstructs the exact reduced arithmetic,
including all domain conditions and widths. Therefore a passing
finite center is both necessary and sufficient for a finite input
realization.

## 7. Complete closure and controls

After the restricted first row, the sixteen initial states produce
44 distinct states. Breadth-first closure with all four input pairs
finishes at **285 reachable states and 359 distinct directed edges**.
Every outgoing row has been enumerated, and every listed state is
reachable from the restricted first row. At every state, all three
possible input centers are tested: empty, one-bit zero, and one-bit
one. All **855** center tests reject.

A width-one eligible input has value one and never takes a radial
row. Its center is tested directly at each of the sixteen initial
states; all sixteen tests reject. A zero-width input cannot satisfy
the positive-width endpoint hypothesis. These cases cover every
finite input width, proving the finite-word obstruction.

The graph is **not acyclic**. In particular, it has self-loops at
`(233,226,41,1)` and `(234,225,42,0)`. Such formal infinite radial
paths do not give a finite-middle counterexample: any finite input
must stop at its exact center, and all reachable centers reject.

The endpoint hypothesis is necessary. If removed, reduced input 2
at width 6 (`000010`) realizes all eight operations. Its radial pairs
are `(0,0),(1,0),(0,0)`. Both the direct integer arithmetic and exact
finite-center recognizer accept it. This positive control checks that
the center machinery is capable of acceptance and that the forbidden
first `(0,0)` row matters.

The independent validator imports no producer arithmetic. It uses
phasewise set composition for radial rows and individual bit-column
addition for centers; it reconstructs every successor, all reachability,
and every center outcome. It also reconstructs 2,047 original guarded
prefixes using **full binary integers with their width-seven exteriors**,
for every `W` of widths zero through ten. It verifies the phase-7 shape,
the phase-13 complement identity, and the reduced obstruction. Their
outcomes are:

| Original prefix outcome | Inputs |
| --- | ---: |
| Complete | 298 |
| Domain exit at phase 14 | 1,473 |
| Domain exit at phase 16 | 63 |
| Domain exit at phase 18 | 142 |
| Domain exit at phase 19 | 71 |

These are finite implementation controls, kept distinct from the
complete graph proof. The width-11 middle 44 independently checks
the sharpness of the guard count. Tests additionally corrupt a graph
edge and a center mask to confirm that incomplete or altered evidence
is rejected, compare the unrestricted recognizer with independent
arithmetic on all positive-width inputs through width eight, and
check selected width-64 guarded words.

## 8. Why the previous capped route is no longer needed

The earlier exact twenty-phase probe fixed all three outer `(0,0)`
rows and reached its unchanged 100,000-state budget. Its last complete
row left 100,240 discovered states, 72,866 expanded states, 27,374
pending states, and 82,320 edges. Its 218,598 rejecting center tests
did not prove all-width exclusion, because closure was incomplete.

This proof does not increase that budget or reinterpret its pending
rows. The algebraic shape (7), complement conjugacy, and endpoint
invariant remove unnecessary temporal phases and replace them with
the eight-operation obstruction. The new complete graph closes far
below the same cap. The old artifact and its incomplete status remain
unchanged.

## 9. Reproduction and scope

```bash
python3 scripts/certify_binary_zero_guard.py
python3 scripts/validate_binary_zero_guard.py
python3 -m unittest tests.test_binary_zero_guard
```

The source-bound artifacts are
[`binary_zero_guard_certificate.json`](../results/binary_zero_guard_certificate.json)
and
[`binary_zero_guard_validation.json`](../results/binary_zero_guard_validation.json).
The certificate records the full state list, initial transitions,
successor lists, center masks, controls, and source hashes. The validator
checks those hashes before rebuilding the mathematical evidence.

This package adds a necessary carry rule for actual guarded prefixes.
It leaves completed-return guard production, arbitrary waiting gaps,
and indefinite actual reinjection to their respective investigations.
It makes no claim of a new Lychrel number or a decimal existence proof.
