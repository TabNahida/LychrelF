# Actual binary waiting loops: infinite families and reset compatibility

## 1. Actual waiting need not end

The previous [variable-return investigation](binary-variable-returns.md)
showed that arbitrary-gap boundary graphs remain nonempty at every
width. Their free central carries did not establish an actual infinite
waiting run. The present result supplies actual finite middles that
wait forever, together with exact padding and reset identities.

For every exterior width `w >= 3`, put `B=2^w` and retain exterior

\[
K_w=(\text{low},\text{high})=(0,3B/4-1).
\]

Each waiting loop consists of two additions with overflow word `01`
and returns to `K_w`. For `t >= 0`, define the literal middle words

\[
A_t=1^t1010^t,\qquad B_t=1^{t+1}1010^t.
\]

**Actual infinite-loop theorem.** At `K_w`, these middles satisfy

\[
A_t\longmapsto B_t\longmapsto A_{t+1}                  \tag{1}
\]

under successive waiting loops. Every loop has its prescribed
high carries `(1,0)`. No full integer in these trajectories is a
palindrome. In particular, a finite actual middle can execute
infinitely many waiting loops and never reset.

This family is a reparametrization of an already known binary
shell, not a new binary Lychrel existence theorem. The exact
identification and a broader conjugacy are given below. The useful
consequence for the current search is that an argument requiring
every actual waiting gap to terminate is false. Infinitely many
completed variable returns remain a different question: an infinite
wait completes no later reset or return.

The other main results are:

- Padding a middle by `E(W)=1W0` preserves its entire waiting-loop
  domain and exact number of completed loops before an exit.
- A reset transforms this padding into zero padding. Every actual
  reset completes the visible exterior recovery to `S_w`, although
  its last high carry may differ from the prescribed return word.
- One or more padding pairs force that last high carry to zero;
  they do not change whether the recovery encounters a palindrome.
- A complete bounded initial-width audit resolves all 8,191
  middles of widths at most twelve by actual exit or a proved
  normalized cycle. This is secondary finite-domain information,
  not a classification at arbitrary initial widths.

## 2. The exact partial waiting map

Let `M` have specified width `m >= 0`, put `C=2^m`, and retain
leading zeroes in every reversal `R_m`. The full integer is

\[
n=(3B/4-1)BC+MB.
\]

The first step follows the prescribed exterior transition
`K_w -> (B-3,3B/4)` precisely when `M+R_m(M) >= C`. If it does,
put

\[
U=M+R_m(M)-C,\qquad V=U+R_m(U)+1.                       \tag{2}
\]

If `V<C`, the pair is a waiting loop with

\[
G(M,m)=(C+V,m+1).                                        \tag{3}
\]

If `V>=C`, it is instead a reset to `J_w=(0,3B/4)` with

\[
H(M,m)=(V-C,m+1).                                        \tag{4}
\]

The first failure means leaving the specified waiting path; it
does not mean that ordinary reverse-and-add terminates. Likewise
a reset is an actual branch, not a failed arithmetic operation.
The exact formulas and their uniformity in `w` were derived in
the preceding variable-return note.

## 3. Padding commutes with loops and preserves their domain

At width `m+2`, the padded word has value

\[
E(M)=2C+2M,
\qquad R_{m+2}(E(M))=2R_m(M)+1.                          \tag{5}
\]

Consequently its first middle sum is

\[
2C+2(M+R_m(M))+1.
\]

It is at least the new modulus `4C` if and only if
`M+R_m(M)>=C`. Equality is decided exactly because the middle sum
is an integer: the failure boundary gives at most `4C-1`.

When the first step is compatible, its new intermediate middle is

\[
U_E=2U+1.
\]

At its required width `m+2`, this is the word `0 U 1`, so

\[
R_{m+2}(U_E)=2C+2R_m(U),\qquad V_E=2C+2V.               \tag{6}
\]

Thus `V_E<4C` exactly when `V<C`. On this identical loop domain,

\[
\boxed{G(E(M))=E(G(M)).}                                 \tag{7}
\]

Indeed, both sides have value `6C+2V` and width `m+3`.
If the pair resets instead, (6) gives the output `2(V-C)` at
width `m+3`, namely

\[
\boxed{H(E(M))=0\,H(M)\,0.}                             \tag{8}
\]

Induction extends these identities to every number `p >= 0` of
padding pairs. In particular, padding cannot postpone a waiting
exit, remove one, or manufacture a longer finite loop run. It
preserves whether the next event is a first-carry failure, another
loop, or a reset. At a reset the output is `0^p H(M) 0^p`.

These are actual finite-middle statements. No free central carry
or boundary-only approximation enters their proof.

## 4. Direct proof of the infinite two-phase family

Set `q=2^t`. The relevant values and reversals are:

| Quantity | Phase A | Phase B |
| --- | --- | --- |
| Middle width | `2t+3` | `2t+4` |
| Modulus C | `8q^2` | `16q^2` |
| M | `C-3q` | `C-3q` |
| `R_m(M)` | `6q-1` | `12q-1` |
| U | `3q-1` | `9q-1` |
| `R_m(U)` | `C-6q` | `C-15q` |
| V | `C-3q` | `C-6q` |

These formulas follow from the literal words, not interpolation.
For example, in phase A,

```text
M       = 1^t 101 0^t,
reverse = 0^t 101 1^t,
U       = 0^(t+1) 10 1^t,
reverse = 1^t 01 0^(t+1).
```

The corresponding values are `(8(q-1)+5)q`, `5q+(q-1)`,
`2q+(q-1)`, and `(4(q-1)+1)2q`. In phase B they are

```text
M       = 1^(t+1) 101 0^t,
reverse = 0^t 101 1^(t+1),
U       = 0^t 1000 1^t,
reverse = 1^t 0001 0^t,
```

with values `(8(2q-1)+5)q`, `5(2q)+(2q-1)`,
`8q+(q-1)`, and `(16(q-1)+1)q`. The formulas include `t=0`.

In both phases, `U>=0` and `0<V<C` for every `q>=1`, proving
the two required carry conditions. Equation (3) gives
`A_t -> B_t`; applying it in phase B gives the phase-A formula
with `q` replaced by `2q`, proving (1).

At every even-indexed full integer the exterior is `K_w`, which
starts with one and ends with zero. At its intervening step the
high exterior is `3B/4`, beginning `11`, while the low exterior
is `B-3`, ending `01`. Their second and penultimate bits differ.
For `w>=3` this proves nonpalindromicity in all phases, including
the initial one. Induction on (1) proves an infinite actual
reverse-and-add trajectory with no palindrome.

For phase A the complete numeral is

\[
10\,1^{w+t-2}\,101\,0^{w+t}
=101\,1^k\,101\,0^k\,000,\qquad k=w+t-3.                \tag{9}
\]

The right side is the known four-addition binary shell. This
identifies exactly what has been recovered. The new role here is
as a concrete obstruction to forcing termination of an actual
waiting segment at fixed exterior width seven or any larger
fixed width.

## 5. Exact conjugacy to the raw binary core map

The correspondence extends beyond the displayed family. Let a
middle begin with one and write it as `M=1W`, where `W` has width
`ell`, value `x`, and `b=2^ell`. Thus `M=b+x`, `m=ell+1`, and

\[
R_m(M)=2R_\ell(x)+1.
\]

Its intermediate `U` from (2) is

\[
z=x+2R_\ell(x)+1-b.
\]

The raw binary core map already studied in the repository is

\[
F_2(x)=z+R_{\ell+1}(z)+1,                                \tag{10}
\]

defined precisely when `z>=0` and `F_2(x)<2b`; the upper bound
`z<2b` is automatic. Equations (2)--(3) now give

\[
\boxed{G(1W)=1F_2(W)}                                    \tag{11}
\]

with exactly equivalent domains. A negative `z` is the first-carry
failure; an image at least `2b` is the reset branch, whose middle
value is `F_2(x)-2b` at width `ell+2`.

Every successful loop outputs a leading-one middle. Thus any
actual waiting trajectory, even if its initial middle begins with
zero, reduces after at most one loop to this raw binary core
problem. Indefinite raw-core continuation and indefinite waiting
are equivalent under (11); arbitrary-width continuation is not
classified by this note. Existing core cycles transfer to actual
waiting families, while an indefinitely growing aperiodic core
orbit, if one exists, is not ruled out.

## 6. Every reset permits visible recovery; carries still matter

Suppose the pair resets and put `R=V-C`, at width `n=m+1`.
Every such reset satisfies

\[
m\ge2,\qquad R\equiv0\pmod2,\qquad R<2^{m-1}.           \tag{12}
\]

To prove this, let `a` be the sum of the two endpoint bits of
`M`. Since its first addition has incoming carry zero and
outgoing carry one, `a` is one or two. If `a=1`, the endpoint
bits of `U` are high zero and low one. If `a=2`, its low bit is
zero and its high bit is at most one. Thus their sum is at most
one. For the second addition to have outgoing carry one, that
endpoint sum must be one and its inward high carry must be one.
The output remainder consequently has both endpoint bits zero:
the low sum is `1+1=2`, and the high sum is `1+1-2=0` after
removing overflow. This proves (12). Width zero cannot pass the
first step, and the only width-one first-step success loops,
so the coincident-column exception cannot be a reset.

At width `n`, the reset middle `R` therefore begins `00` and ends
`0`. With `D=2^n`, define

\[
Q=R+R_n(R),\qquad T=Q+R_n(Q).                            \tag{13}
\]

Here `R<D/4` and `R_n(R)<D/2`, so `Q<3D/4<D`.
The first recovery has high carry zero and reaches exterior
`(3,3B/4)` with middle `Q` at width `n`.

The second recovery has high carry `h=floor(T/D)`, possibly one.
Its high sum is `3B/2+h`; division by two still leaves high
exterior `3B/4`, while the inserted middle bit is `h`. The exact
new middle is consequently

\[
hD+(T-hD)=T
\]

at width `n+1`. Thus **every reset reaches visible exterior
`S_w=(6,3B/4)` after recovery**. The specifically prescribed
zero-carry recovery is compatible if and only if `T<D`.

For a reset from an `E^p`-padded middle, (8) gives `2^p R` at
width `n+2p`. Because `Q<D`, its first recovery is `2^p Q`,
and its second is `2^p T`, at final width `n+2p+1`. Its last
high carry is

\[
\left\lfloor\frac{T}{2^{n+p}}\right\rfloor.               \tag{14}
\]

Since `T<2D`, (14) is zero whenever `p>=1`. One padding pair
therefore guarantees the prescribed high carry even when the
unpadded reset has the other carry.

For example, `M=63` at width six resets to `R=30` at width
seven. Its recovery values are `Q=90` and `T=135`. Since
`135>=128`, its recovery carries are `(0,1)`, yet its visible
exterior still returns to `S_w`. Applying one padding pair
gives final middle 270 at width ten and recovery carries
`(0,0)`. This control prevents incorrectly equating a failed
prescribed carry test with failed visible recovery.

All four reset/recovery states except the intermediate recovery
have unequal exterior ends and cannot be palindromes. At that
intermediate state, the full integer is a palindrome precisely
when

\[
Q=R_n(Q).                                                \tag{15}
\]

Zero padding preserves (15), so it cannot remove or introduce
this palindrome. The middle `11` resets to zero and encounters
a palindrome during recovery, with or without padding. The
middle `1111` gives `R=6`, `Q=18`, `T=27`; `10010` is not a
palindrome, so its entire reset and recovery is nonpalindromic
for every exterior width and every padding count.

## 7. Normalized actual-loop classification in a bounded initial range

Normalize a middle by stripping every available exterior pair
`1...0`, retaining every other leading zero. Equation (7),
including equivalent domains, proves that this is an exact
quotient of the partial waiting map. The normalized successor
is `N(G(M))` whenever the pair is a loop.

Each loop adds one bit; removing `a` padding pairs subtracts
`2a` bits. If a normalized orbit repeats after `p` loops and
has removed `g` pairs in that cycle, then

\[
p=2g>0.
\]

Moving the padding through the maps by (7) proves the exact
unnormalized identity `G^p(M)=E^g(M)`. Hence a detected normalized
cycle proves indefinite actual waiting, rather than just a
long finite run. Earlier states entering it inherit indefinite
continuation. Conversely, a first-carry failure or reset is an
exact next event for every padded representative of that state.

Every middle of every initial width zero through twelve was
enumerated, including zero and all leading-zero words. Each
normalized orbit was followed until an exit or an exact repeated
`(value,width)` pair, with limits of 64 maps and normalized width
64. Every case resolves before either limit:

| Outcome | Initial middles |
| --- | ---: |
| First-carry failure after zero or more loops | 4,159 |
| Reset after zero or more loops | 2,966 |
| Entry into a proved indefinite normalized cycle | 1,066 |
| Unresolved at a cap | 0 |
| Total | 8,191 |

The largest number of completed loops before a recorded outcome
is 13; the largest normalized width visited is 14. Leaving the
initial width range is allowed. No reset outcome claims that
subsequent ordinary reverse-and-add terminates or reaches a
palindrome.

Exactly these nine normalized cycles are reached, each with two
loops and one absorbed padding pair:

| First middle | Second middle |
| --- | --- |
| `101` | `1101` |
| `10001` | `101011` |
| `10010001` | `101110011` |
| `1010010101` | `11010101101` |
| `10010010001` | `101110110011` |
| `10100101101` | `110100101101` |
| `11100000001` | `101110001111` |
| `101000101101` | `1101001011101` |
| `101010100101` | `1101011101101` |

Their two-loop padding identities are independently verified by
full integer arithmetic. They are instances of the existing
binary core architecture under (11), not new types of Lychrel
construction. The list is complete only for cycles reached from
the specified finite initial range; no larger-width or aperiodic
classification is inferred.

## 8. Scope of the advance and independent verification

The initial question admitted a possible universal finite bound
on actual waits. The family (1) disproves that possibility.
The padding calculation also rules out a different shortcut:
simply inserting symmetric `1...0` buffers does not create longer
finite waits, since it preserves the exact exit time and branch.
It can change the prescribed recovery carry after the eventual
reset, as (14) shows.

An early recovery estimate suggested that two padding pairs
might be needed to guarantee the zero carry. The endpoint
constraints in (12) improve that estimate to one and prove
that the first recovery never fails. More importantly, tracking
the inserted bit reveals that an unpadded final carry one still
completes the visible exterior return. The explicit `63/6`
control preserves this distinction.

No relaxed arbitrary-gap graph was expanded. The only exhaustive
classification is the finite initial range stated above. Infinite
claims depend on the exact identities and invariant families,
not on long numerical runs.

The independent validator imports no package implementation. It
constructs full binary integers at `K_w`, performs ordinary
reversal and addition, and extracts both the middle and high
carry from the resulting integers. It independently replays all
8,191 classified inputs, verifies the cycle padding identities,
and checks the infinite-family formulas at 40 parameter/phase
controls through parameter 128, each at exterior widths 3, 7,
and 20. These numerical controls supplement the geometric-word
proof of Section 4.

For all middle widths zero through ten, it also checks padding
domain equivalence at padding counts 1, 2, and 5; every reset's
endpoint constraints and recovery at padding counts 0, 1, and 2;
and the raw-core conjugacy for every leading-one input. Tests
retain the carry-one recovery example, palindrome controls,
leading zeroes, and explicit unresolved outcomes under reduced
caps. They reject a false exit status or a lost middle width.

```bash
python3 scripts/certify_binary_waiting_loops.py
python3 scripts/validate_binary_waiting_loops.py
python3 -m unittest tests.test_binary_waiting_loops
```

All files are new and use the `binary_waiting_loops` prefix;
all previous packages remain frozen. The research problem now
has a firmer separation: actual infinite waiting is possible,
actual reset and recovery are explicitly understood at this
interface, and infinitely many coherent completed normalized
returns still require a different argument.
