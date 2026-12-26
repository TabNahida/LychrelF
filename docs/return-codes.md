# Binary codes for trajectories that never meet

**English** · [简体中文](return-codes.zh-CN.md) · [Topic index](topics.md)

In base 802 there are **at least 137,438,953,470 pairwise disjoint
Lychrel trajectories starting at 1,000 digits**. Two trajectories
are disjoint if they never meet, even at different times. We can count
the classes represented by this construction exactly. The number of
classes among all Lychrel numbers of that width could be larger.

## 1. Building a number from a message

For each base use the four [lists of digit pairs](../results/return_codes.json)
labelled `P`, `A`, `B` and `S`. Read a binary message in order, replacing
a zero with `A` and a one with `B`. Prepend `P` and append `S`.
Each pair gives a high digit and a low digit, **both read from the outside**.
Fill the centre with $k\ge0$ copies of $d$. Lengths of the four lists
below are in pairs. A return takes $p$ additions and adds $g$ central digits.

| Base | $p$ | $g$ | $d$ | P | A | B | S | Width for any $m$ bits |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 426 | 8 | 4 | 85 | 758 | 66 | 622 | 47 | $1610+1244m$ |
| 802 | 8 | 2 | 534 | 108 | 8 | 8 | 106 | $428+16m$ |
| 2313 | 8 | 2 | 408 | 287 | 12 | 22 | 4 | $582+44m$ |
| 134216195 | 9 | 1 | 133690886 | 159 | 60 | 71 | 66 | $450+142m$ |

Add twice the difference between the two loop lengths to $k$ for
each zero to obtain the stated common width. Any further padding works.
At each such width there are at least $2^m$ disjoint trajectories.
For example, these two 476-digit starts differ in the second bit.

```sh
python3 -B -I scripts/return_codes.py --base 802 --bits 010
python3 -B -I scripts/return_codes.py --base 802 --bits 000
```

The [carry graph](return-minima.md) explains why the substitution
works. The prefix reaches a unique cut. Each loop goes from that cut
back to itself. The suffix reaches a stable middle that accepts more
copies of the same digit. Concatenation therefore works at every
message length. A fixed mismatch in the prefix at each phase rules out
palindromes, including the starting number.

## 2. Exactly when trajectories meet

Let $N(w,k)$ denote the starting integer with message $w$ and actual
central length $k$. The [Lean proof](../formal/ReturnCode.lean) gives

```math
T_b^p N(w,k)=N(w,k+g).
```

```math
\exists i,j\ge0,\quad T_b^i N(w,k)=T_b^j N(v,h)
\quad\Longleftrightarrow\quad w=v\ \text{ and }\ k\equiv h\pmod g.
```

After a meeting the sequences of length increases must agree forever.
So the time shift preserves the cyclic overflow string. Compare the
arbitrarily long central runs as well. These tests leave only the
zero phase shift, except for shift 4 in bases 426 and 802. The latter
is excluded by the 130th and second outer pairs respectively, counting
from one. At equal phases, advance to phase zero. Two different messages
first differ at a choice between `A`, `B` and the end marker `S`.
Each possible pair of lists differs before the shorter one ends. This
also distinguishes a message from any proper extension. With the message
fixed, equality of widths forces the same residue. Conversely the smaller
central length catches up by whole periods.

## 3. The exact count within the family

Put $D_0=2(|P|+|S|)$, $u=2|A|$, $v=2|B|$, and $N=D-D_0$ for
a target width $D$. For $N<0$ set $F_g(N)=0$. Otherwise use

```math
F_g(N)=\min(g,N+1)+F_g(N-u)+F_g(N-v).
```

Prepending a bit costs $u$ or $v$ digits. With the empty message we
can realize every growth offset from zero through $\min(g-1,N)$
before one period ends. The remaining space is central padding.
Different offsets give distinct residues. This counts every represented
merge class at that width, including starts at intermediate phases.
[Lean checks the recurrence and the bijection](../formal/ReturnCensus.lean).

In base 802 the 572 spare digits fit at most 35 bits. Even a 35-bit
message leaves 12 digits, so both residues occur for every message.
There are $2^{36}-1$ messages and twice that many merge classes.
Using phase zero alone gives exactly $F_1(N)$ messages at width $D$.

```sh
python3 -B -I scripts/return_codes.py --base 802 --width 1000
```

## 4. A rank gap for a finite return test

Fix $b,p,g,D$. Accept a canonical word if the result of $p$ additions
has gained $g$ digits and still has the same first and last
$\lfloor D/2\rfloor$ digits. There is no prescribed middle or growth
schedule in this test. Use its indicator as an arithmetic tensor with
one variable per digit.

**Ordinary order.** The matrix across the middle cut contains an
identity of size $F_1(N)$. Use all phase-zero messages fitting the width
and pad their middles to length. The diagonal works by the return.
For a crossed pair, the common exterior forces the schedule. Indeed
if the outer sum is $q$, the next sum is either $2q+H$ with
$`H\in\{0,1\}`$ and $q+H<b$, or $1+(q\bmod b)$ on growth with $q\ge b-1$.
Check all paths back to the original sum with the specified $p,g$.
Only the displayed schedule survives for each of the four prefixes.

After the common prefix and any common loops the cut is still unique.
At the first different choice, mixing the high list from one side with
the low list from the other leaves no possible cut before either list
ends. The [local checker](../scripts/return_codes.py) checks all six
ordered crossings, including the end marker. In base 802, mixing `A`
and `B` fails immediately, mixing `B` and `S` by the sixth pair.
This proves the identity over every field, also if we additionally
require Lychrel membership on either convention. The off-diagonal
test here is failure of a specific return.

**Paired order.** Read matching outer pairs first. Between pairs the
finite test above has rank bounded by

```math
1+\binom{p}{g}4^{p-g}\bigl(2(b+1)\bigr)^g.
```

Choose the schedule, then keep two carry bits for each ordinary step,
and a low bit and an offset from $-1$ through $b-1$ for each growth
step. The extra state starts the scan. Once only the middle remains,
its initial length is zero or one. Simulate its columns with the stored
incoming low carries. Check the outgoing high bit on ordinary steps.
On growth, prepend the stored offset plus the outgoing carry, requiring
a valid digit. The length of this middle never exceeds $g+1$.
These final tests depend only on the state and the possible centre digit.
A single-digit input can be checked directly. Every accepting assignment
reconstructs a real orbit, whose digits and carries are unique. Thus
summing path counts gives the indicator, and the state count bounds
the matrix rank. A cut inside a pair costs at most another factor $b$.

For the full infinite-time membership problem, see the separate
[set-intersection construction](lychrel-intersection.md). The paired
upper bound here is only for the finite return test.

## 5. Verification

```sh
xmake -j 4 return_codes
python3 -B -I scripts/return_codes.py
python3 -B -I scripts/return_codes.py --scan --jobs 1
python3 -B -I scripts/return_proofs.py --jobs 2
```

The first Python command checks the paths, mismatches and crossed
labels without searching. The second also rebuilds the [useful graphs](../results/return_graphs.json)
with both native methods. The last builds and replays [the four families](../results/return_proofs.json)
in Lean and Nanoda. The tensor argument in Section 4 uses the local
path checks and the reasoning above. It is outside the kernel replay.
