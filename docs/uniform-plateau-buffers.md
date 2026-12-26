# Constant-center inflation defeats fixed history plus the seed residue

**English** · [简体中文](uniform-plateau-buffers.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

There are infinitely many base-1634 raw plateau words with all of the
following properties:

- Eleven consecutive raw plateau predecessors.
- Stable compressed endpoints `(1630, 1)`.
- First noncritical inner radial depth three, with drive one.
- Exactly the width-dependent `021` residue modulo 1633.
- The automatic `021` parity residue modulo 1635.

The smallest member of the explicit family constructed here has raw word
width **1629**. Thus eleven predecessors plus both elementary reversal
residues do **not** imply the observed seed-specific depth-two property.
The residue candidate for the width-two ancestor is zero, but the word
is not the saved `021` state at that width. This directly illustrates
why the [maximal-history selector](raw-plateau-history.md) requires
history `width - 2`, rather than a fixed predecessor depth.

The proof uses a new all-width constant-center insertion identity and
one finite eleven-step chain. A single capped solver query discovered
the small chain; independent integer arithmetic verifies it and the
width-1629 expansion. No solver negative result is used. No actual
base-1634 `021` maps beyond the saved 8190-map prefix were computed.

The infinite family has fixed history depth eleven. It is not a claim
of arbitrary history depth, seed reachability, an infinite trajectory,
or a Lychrel number. Except for the first member, no claim about
membership in the actual `021` orbit is made.

## 2. A protected uniform center

All digit arrays in this document are least significant first. Widths
and zeros are retained. For an even base `b >= 4`, write a compressed
word as

```math
V=A\,x^L\,B,\qquad |A|=|B|=p,\quad L\ge4,
```

where `x^L` denotes L repeated copies of the digit x. This is word
concatenation, not exponentiation. Its raw word is `W = [1] + V`.
A continuing compressed map is

```math
H=V+R_m(V)+1,\qquad V'=H+R_m(H),\quad |V'|=m+1.
```

Define the two stable carry bits and the resulting bulk digit by

```math
c=\lfloor2x/b\rfloor,\qquad h=2x-(b-1)c,
```

```math
d=\lfloor2h/b\rfloor,\qquad T_b(x)=2h-(b-1)d.\qquad\text{(1)}
```

Every quantity in (1) is a legal digit or bit. Because b is even,
`2x` and `2h` cannot equal the odd critical value `b - 1`. Therefore
one column in either constant region resets its incoming carry:

- At a column of opposite sum `2x`, the outgoing carry is c for
  either incoming bit.
- At a column of opposite sum `2h`, the outgoing carry is d for
  either incoming bit.

Consequently

```math
T_b(x)\equiv4x\pmod{b-1}.\qquad\text{(2)}
```

The endpoint digits zero and `b - 1` are fixed separately. If
`0 < x < b - 1`, then `T_b(x)` is the representative of `4x`
modulo `b - 1` in that same open interval, because `b - 1` is odd.

### 2.1 Exact insertion lemma

For fixed A, B, and x, continuation is independent of L as long as
`L >= 4`. If continuation holds, there are flanks A' and B', each of
width `p + 2` and independent of L, such that

```math
\boxed{F_b([1]+A\,x^L\,B)
=[1]+A'\,T_b(x)^{L-3}\,B'.}\qquad\text{(3)}
```

Here F is the raw core map, not canonical ordinary reverse-and-add.

To prove (3), number the compressed input columns `0,...,m-1`, with
`m = 2p + L`. Its constant center occupies `p,...,p+L-1`. The first
addition reaches stable carry c after column p, so

```math
h_i=h\qquad(p+1\le i\le p+L-1).
```

The lowmost central h digit can be exceptional; every subsequent one
is h. Pairing H with its reversal gives the constant opposite sum
`2h` at columns `p+1,...,p+L-2`. The second addition reaches stable
carry d after column `p+1`. Its output digits are therefore

```math
v'_i=T_b(x)\qquad(p+2\le i\le p+L-2).
```

This interval has length `L - 3` and is centered in the new width
`m + 1`: its endpoint indices sum to m. All lower and higher output
columns depend only on the two flanks, x, and the stable carries.
They do not depend on how many identical interior columns were
traversed. The first terminal carry likewise does not depend on L,
which proves the continuation assertion as well as both fixed flanks.

This explains why arbitrary zero padding would be an invalid shortcut:
one must preserve both carry resets and account for the loss of three
protected central columns per map. The lemma supplies those missing
conditions rather than assuming padding is harmless.

### 2.2 Iterating the lemma

Suppose a checked k-step chain starts with center length `L >= 3k+1`.
At phase j, its protected center has

```math
p_j=p+2j,\qquad L_j=L-3j,\qquad x_j=T_b^j(x).\qquad\text{(4)}
```

Adding any fixed nonnegative E to the initial center length adds
exactly E copies of x_j at phase j and leaves every displayed flank
unchanged. Induction using (3) proves every expanded chain map. This
works for both parities of E; no even-length restriction is needed.

## 3. A small chain with a protected center

The discovered base-1634 ancestor is

```text
[1, 0, 0, 852, 22^37, 1633, 476, 892]
```

Its width is 44, its two compressed flanks have width three, and its
initial protected center has length 37. The eleven raw maps all
continue. Their protected center digits are

```text
22, 88, 352, 1408, 733, 1299, 297, 1188, 1486, 1045, 914, 390
```

At phase eleven, the raw word has width 55 and the following form:

```text
[1] + A + 390^4 + B

A = [1630, 3, 1631, 514, 1626, 242, 1026, 1459, 1405, 1132,
     714, 1188, 1004, 1422, 390, 390, 390, 390, 390, 390,
     390, 390, 390, 390, 390]
B = [390, 390, 390, 390, 390, 390, 390, 390, 390, 390,
     1422, 1003, 1187, 715, 1133, 1404, 1459, 1026, 241,
     1626, 515, 1632, 2, 1630, 1]
```

The actual exact flanks are stored phase by phase in the certificate;
the displayed final expression is also checked by the independent
validator. The protected central run may be shorter than the maximal
constant run: only the conservative length in (4) is needed.

The final radial vector begins

```text
[1631, 1633, 1633, 2146, 2141, 1868, 1267, 2485, ...]
```

Thus its stable outer sum is below 1633; its first two inner sums are
critical; and its third inner sum generates the boundary carry.
The current and next words stay on the plateau, and the next
compressed low digit is again 1630.

The saved full formula uses canonical representatives for initial
opposite pairs: either the low digit is zero or the high digit is
1633. Every legal radial sum has such a representative, so this
symmetry reduction loses no radial evolution. The imposed constant
center is a deliberate restricted search family. One query, with a
15-second solver limit and an 18-second process limit, returned SAT
in about 8.99 seconds. No claim is based on exhausting other families.

## 4. Matching the exact seed residue by changing only the center

The unexpanded final word has compressed digit-sum residue
`r = 550` modulo `M = 1633`, final center digit `x = 390`, and width
`n = 55`. The required `021` residue at raw width n is

```math
q(n)=\frac{2(4^{n-2}-1)}3\pmod M.\qquad\text{(5)}
```

Division in (5) is exact before reduction. Here three is also a unit
modulo M. The order of four modulo M is exactly 385:

```math
4^{385}\equiv1\pmod{1633},
```

and reducing 385 by any prime divisor 5, 7, or 11 fails that equality.
Thus q has period 385. Moreover

```math
\gcd(385\cdot390,1633)=1.
```

An insertion of E digits changes the actual residue to `550 + 390E`,
while the required residue becomes `q(55+E)`. Write

```math
E=s+385t,\qquad0\le s<385.
```

For each s, the exact condition is the linear congruence

```math
t\equiv
\bigl(q(55+s)-550-390s\bigr)(385\cdot390)^{-1}
\pmod{1633}.\qquad\text{(6)}
```

There is one solution class for each s. Evaluating these 385 finite
congruences gives the smallest nonnegative insertion **E = 1574**, with
`s = 34` and `t = 4`. In particular,

```math
550+390\cdot1574\equiv q(1629)\equiv402\pmod{1633}.\qquad\text{(7)}
```

This is a finite arithmetic classification of insertion lengths, not a
trajectory search. The minimality claim concerns only this explicit
constant-center family and this fixed small chain.

The period of the complete matching condition is

```math
Q=385\cdot1633=628705.
```

Therefore every insertion `E_j = 1574 + 628705j`, `j >= 0`, gives an
exact eleven-step chain ending at width

```math
n_j=1629+628705j.\qquad\text{(8)}
```

Its final protected center is `390^(1578+628705j)`. All final flanks
remain identical, so every family member has decision depth three and
drive one. This proves the infinite-family statement in Section 1.

Every P2 word automatically has compressed residue zero modulo `b+1`
for odd compressed width and two for even compressed width, as derived
in the preceding history document. Thus the family also satisfies the
appropriate `021` residue modulo 1635. Since 1633 and 1635 are coprime,
it matches the combined width-dependent residue modulo `1634^2 - 1`.
This adds no reachability claim.

## 5. Why the first member is not the saved seed state

For E = 1574, the initial width is 1618 and the final width is 1629.
Every phase has the corresponding seed residue modulo 1633; this also
follows backwards because four is invertible modulo 1633. The final
candidate width-two ancestor inferred from that residue is zero.

At raw width 1629 the actual `021` input step is 1626. The frozen
reachable-plateau record at that step has compressed endpoint pair
`(953, 0)`, whereas the constructed word has `(1630, 1)`. This saved
comparison proves that this particular matching-residue word is not
that seed state, without computing any new seed step.

The required maximal history here would be 1627 predecessors; the
construction establishes eleven. The exact maximal-history selector
therefore remains valid. The counterexample excludes replacing its
growing history assumption by P11 plus these residue conditions.
It does not exclude stronger reachability invariants, a different
fixed history depth, or a proof using the actual width-two ancestor.

## 6. Reproduction and independent verification

```bash
python3 scripts/probe_uniform_plateau_buffers.py
python3 scripts/validate_uniform_plateau_buffers.py
python3 -m unittest discover -s tests -p 'test_uniform_plateau_buffers.py'
```

The generator reads the saved discovery chain and produces a compact
certificate, the finite congruence classification, and the full
width-1629 chain. `--rediscover` makes only the one bounded optional
solver call and prints its result; the default path needs no solver.

The independent validator uses the defining integer raw map with
fixed-width reversal, rather than the production compressed-step
routine. It checks every small and expanded chain map, their next
output maps, every protected center, all 385 congruence classes, the
order certificate, the saved seed comparison, and both basic modular
conditions. Small even-base controls additionally test the insertion
identity for all flanks of width zero or one in bases 4, 6, 10, and 14,
all center digits, and center lengths 4, 5, 6, and 9.

No broad brute-force search or trajectory-cap increase was performed.
The solver did not need a seed-residue constraint: the proved buffer
identity supplied the residue adjustment afterwards. Earlier bounded
P11-plus-residue queries that returned `unknown` remain unresolved as
queries at their original widths; this wider constructive example
settles the proposed all-width implication without reclassifying those
historical outcomes.
