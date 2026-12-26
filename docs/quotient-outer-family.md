# An infinite quotient shell family and an all-width core obstruction

**English** · [简体中文](quotient-outer-family.zh-CN.md) · [Topic index](topics.md)

The earlier explicit outer-shell base family is divisible by four after
its first member, so the universal core obstruction rules out the exact
four-step construction there. This investigation constructs an infinite
outer family inside the necessary residue class `b=2 modulo12`:

```math
b_0=26,\qquad b_{j+1}=4096b_j+14490,\qquad j\ge0.
```

Every member has a shortest outer prefix of width `8+12j`. Nevertheless,
**only the first member can have the specified returning core**. The
stronger all-width result is

```math
\boxed{b\equiv26\pmod{128}\text{ admits the exact four-half-step
returning core if and only if }b=26.}
```

The exclusion follows from a complete 48-state symbolic graph for all
`b=26+128k`, k>=1. It is not an extrapolation of the first two negative
numerical examples. This supplies a structured obstruction to a natural
cross-base extension of the known base-26 construction. Other core return
periods, shell architectures, and Lychrel constructions remain open.

## 1. Dividing the inverse-three numerator by thirteen

An outer prefix of minimum width a necessarily satisfies

```math
2b+7\mid3(-2)^a-1.
```

The earlier family takes the entire positive numerator as the modulus,
which gives bases divisible by four for large even a. To obtain the
necessary core residue `b=2 modulo4`, the modulus must instead be three
modulo eight. For even a>=4 the numerator is seven modulo eight. A fixed
quotient that is five modulo eight changes the modulus to three.

Thirteen is such a quotient, and

```math
3\cdot2^8\equiv1\pmod{13},\qquad2^{12}\equiv1\pmod{13}.
```

Therefore put

```math
a_j=8+12j,\quad M_j=\frac{3\cdot2^{a_j}-1}{13},\quad
b_j=\frac{M_j-7}{2}=\frac{384\cdot4096^j-46}{13}. \qquad\text{(1)}
```

These are integers, and (1) gives the displayed base recurrence. Its
first three values are `26, 120986, 495573146`. The recurrence preserves
`b=2 modulo12`: its multiplier is four modulo twelve and its offset is
six. Thus these bases avoid the known odd-base, divisible-by-four, and
modulo-three core obstructions. Avoiding necessary obstructions is not
a proof of core existence.

For every j>=1, the multiplier is zero modulo 128 and the offset is
26 modulo 128. All later members therefore lie in the arithmetic
progression addressed by the core theorem below.

## 2. Proving the shortest outer width for every index

Let a=8+12j, M=(3*2^a-1)/13, and q=-2. Then M>=59 and

```math
3q^a\equiv1\pmod M. \qquad\text{(2)}
```

We must check both minimality and the forbidden boundary in the
[outer arithmetic criterion](outer-base-arithmetic.md). Membership of
three in the subgroup alone would be insufficient.

### 2.1 All early exponents are too small

For every a>=8,

```math
3\cdot2^{a-4}+1<M.
```

Multiplying by thirteen reduces this inequality to
`14 < 9*2^(a-4)`. Therefore, for `0<=s<=a-4`, neither of the
nonzero integers `3q^s-1` and `q^s+1` can be a multiple of M.
The first would give an earlier inverse-three hit; the second would
give a forbidden minus-one hit. Their nonzero status includes s=0.

### 2.2 The remaining exponents reduce to seven fixed integers

Suppose `3q^(a-r)=1 modulo M`, where r=1,2,3. Subtracting q^r
times that congruence from (2) forces

```math
M\mid q^r-1\in\{-3,3,-9\}.
```

All are nonzero and smaller than 59 in absolute value. Thus a is the
first nonnegative inverse-three exponent.

If instead `q^(a-r)=-1 modulo M`, with r=0,1,2,3, equation (2)
would force

```math
M\mid3q^r+1\in\{4,-5,13,-23\},
```

again impossible. Together with the early range, this excludes every
minus-one hit through exponent a, including a itself.

Let L be the order of q and k the exponent of three in its subgroup.
The first inverse-three exponent is a=L-k. If minus one occurs in the
subgroup, its exponent L/2 is greater than a, hence k>L/2. If it does
not occur, the other branch of the criterion applies directly. Thus
every b_j has an outer shell and its minimum prefix width is exactly a_j.
This proof does not enumerate a potentially enormous multiplicative
orbit and does not assume that M is prime.

The previously proved outer scalar recurrence constructs every shortest
word U in a_j-2 states. The other outer words follow by the original
four equations. The saved finite controls contain the full words and
scalar paths for j=0,...,6, with all four original integer identities
checked at each index. These controls support the implementation; the
size and divisibility argument proves all j.

## 3. Discovery of a stable rejecting core progression

The initial numerical probes used 60,000-state and eight-second caps.
They recovered the width-three base-26 core `[6,14,7]`. In both bases
120986 and 495573146, the complete reachable core graph instead closed
with just 44 states and 44 edges, with no center acceptance. Both runs
completed before either cap. Identical graph sizes suggested a common
arithmetic regime, but did not establish one.

An exact symbolic probe on `b=154 modulo256`, b>=154, then closed with
44 states and 44 edges. Broadening it to `b=26 modulo128`, b>=154,
closed with 48 symbolic states and 48 edges. The extra four states
retain the two possible refinements modulo 256; they are not discarded
by choosing a representative base.

The adjacent progression `b=90 modulo128`, b>=90, did not close under
a 3,000-state exploratory threshold: the atomic source expansion ended
at 3,010 states, with 2,245 still pending. That incomplete probe supplies
no exclusion. In particular, base 2906 belongs to that adjacent class
and has a proved positive core. The distinction between the two classes
is substantive. The three exploratory domains and their exact frontier
counts are preserved in
[a separate record](../results/quotient_core_domain_exploration.json).

## 4. A complete finite symbolic rejection for all core widths

Use folded state

```math
(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)
```

from the [exact core automaton](core-return-automaton.md). The two digit
coordinates are rational affine functions of b. Initialize all four
legal boundary classes on the exact domain

```math
\mathcal D=\{b\ge154:b\equiv26\pmod{128}\}.
```

Apply the exact [symbolic successor recurrence](parametric-core-layers.md)
until no new state/domain pair appears. A domain remains an arithmetic
progression intersected with a closed interval. Equal state/domain pairs
can be merged at any depth for this existence question: future transitions
and acceptance depend only on that pair, not the previous path length.
In particular, the zero-boundary padding loop is retained once rather
than expanded forever.

The complete reachable graph has these shortest-depth layers:

| Depth from an initial state | States | Outgoing edges |
| ---: | ---: | ---: |
| 0 | 4 | 16 |
| 1 | 12 | 16 |
| 2 | 16 | 16 |
| 3 | 16 | 0 |

There are 37 dead states. The only cycle is the zero-boundary padding
self-loop; its other edges lead to the other initial classes. Forty
states have domain D, four have `b=154 modulo256, b>=154`, and four
have `b=26 modulo256, b>=282`. The complete affine digits, domains,
and all 48 edges are in
[the graph certificate](../results/quotient_core_obstruction.json).

Every actual fixed-base path is covered inductively: its initial state
is present, every legal carry choice is represented on its exact domain,
and its successor is retained. Closure therefore covers arbitrarily
many padding steps and every core width, even though the nonpadding
part has only three inward layers. No depth extrapolation is involved.

### 4.1 All possible center equations reject

An odd center requires equal c and d carry pairs and the equation

```math
E(b)=4t-p+2e_L+h_L-b(2e_R+h_R)=0.
```

Only twelve recorded states pass those carry-pair requirements. Their
remaining equations, before the intermediate digit bound is imposed,
are the following triples `(A,C,D)` representing `(A*b+C)/D=0`:

```text
(3,2,8),       (-5,10,8),      (-1,26,16),    (-17,42,16),
(-85,-30,32),  (-117,2,32),    (51,-46,32),   (19,-14,32),
(-181,-414,128), (-309,-286,128),
(-273,58,256), (-529,314,256).
```

None has a root at b>=154. Only three edges pass the even-center carry
requirements. Their low-minus-high expressions are

```math
(-3b-2)/16,\qquad(b-26)/32,\qquad(181b+414)/256,
```

again nonzero throughout D. Additional digit constraints cannot create
an acceptance. Thus the complete graph has neither kind of center.

It follows that no base in D admits the exact returning-core equation
at any width. The base-26 word `[6,14,7]` verifies the positive exception
directly in the four original half-steps. These two facts establish the
claimed complete classification on `b=26 modulo128`.

## 5. Consequence for the quotient family and verification boundaries

All j>=1 in (1) satisfy b_j in D. Consequently every member has a
shortest outer shell, but the known first member is the only one with
the required four-half-step core. This is an all-index obstruction for
this proposed construction, even though all members pass the earlier
necessary base congruences. It does not exclude longer normalized core
periods or unrelated Lychrel constructions in these bases.

The independent validator imports neither symbolic transition engine nor
the graph producer. It reuses the frozen independent Fraction column
solver and independently intersects all digit-integrality and range
constraints for **all 256 carry assignments at all 48 states**. It
checks exact equality of every full outgoing set, both center conditions,
and reachability of every saved state. In total this checks 12,288 carry
assignments and all 48 legal edges over the full unbounded base domains.
It also independently checks the finite outer constructions and the
base-26 integer witness. No finite numerical base sample is used to
justify the all-width arithmetic progression theorem.

```bash
python3 scripts/probe_quotient_outer_family.py
python3 scripts/probe_quotient_core_domains.py
python3 scripts/certify_quotient_core_obstruction.py
python3 scripts/validate_quotient_outer_family.py
python3 -m unittest tests.test_quotient_outer_family -v
```

The new family is new to this repository, without a literature novelty
claim. The general all-base core classification remains open. This
example illustrates why a structured infinite supply of outer shells,
even in the permitted base congruence class, still needs a separate
core argument.
