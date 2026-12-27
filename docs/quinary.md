# A Lychrel number in base five

**English** · [简体中文](quinary.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** There is a base-five Lychrel number of
**every length from 1,589 digits on**. Each avoids palindromes even
when the starting number is tested. The
[first 1,589-digit example](../results/quinary_heads.txt#L1) takes 69
additions to reach a particularly simple infinite family. The
minimum possible length of a base-five Lychrel number is open.

## 1. The proof from two digit strings

Use the first line of [these eight numbers](../results/quinary_digits.txt).
Read from the most significant end, retaining every trailing zero.
Split its 1,622 digits into $X,M,Y$ of lengths 623, 376 and 623.
Superscripts on digits mean repetition. With $T$ denoting ordinary
reverse-and-add in base five, the crucial identity is

```math
W(k)=X\,4^k M\,0^k Y,\qquad T^{22}(W(k))=W(k+5)\qquad(k\ge0).
```

Let $v_i=T^i(W(0))$ for $0\le i<22$. Split each $v_i$ at the same
distance of 623 digits from each end. In phase $i$, insert $k$
copies of $a_i$ after the left cut and $k$ copies of $4-a_i$
before the right cut. Call the resulting numeral $V_i(k)$. To get
$a_i$, take four times the **preceding** bit before position $i$ in the cyclic string
`0110010101011100010101`. Thus $a_0=4$.

```math
T(V_i(k))=V_{i+1}(k)\quad(0\le i<21),\qquad
T(V_{21}(k))=V_0(k+5).
```

**Why three checks suffice.** Put $z=5^k$. Each inserted block
has value $a_i(z-1)/4$ or $(4-a_i)(z-1)/4$. Concatenating another
block shifts the preceding digits by a fixed power of five or by
$z$. Hence the value, its reversal and the claimed next value
are polynomials of degree at most two in $z$. Reversing a word
ending in zero simply gives leading zeros, with no effect on its
value. In the last equation replace $z$ on the right by $5^5z$.
Equality at $k=0,1,2$ proves all 22 equations identically.

In **every phase** one of the first six opposite pairs disagrees.
All six are outside the insertions. The leading digit also stays
nonzero. Induction gives canonical, nonpalindromic words forever.
The [shorter seed](../results/quinary_heads.txt#L1) supplies the
last piece. Direct addition verifies its first 69 steps and the
arrival at $W(0)$.

The following check runs from the repository root with Python 3.
It uses no search code, proof assistant or third-party package.

```python
from pathlib import Path

def step(x):
    n = int(x, 5) + int(x[::-1], 5)
    out = ""
    while n:
        n, d = divmod(n, 5)
        out = str(d) + out
    return out

def digits(name):
    s = Path("results/quinary_" + name + ".txt").read_text().splitlines()[0]
    assert s and s[0] != "0" and set(s) <= set("01234")
    return s

u = digits("heads")
v = [digits("digits")]
assert (len(u), len(v[0])) == (1589, 1622)
for _ in range(69):
    assert u != u[::-1]
    u = step(u)
assert u == v[0]
for _ in range(21):
    v.append(step(v[-1]))

def phase(i, k):
    y = v[i]
    a = 4 * int("0110010101011100010101"[i - 1])
    return y[:623] + str(a)*k + y[623:-623] + str(4-a)*k + y[-623:]

for i, y in enumerate(v):
    assert len(y) > 1246 and y[:6] != y[:-7:-1]
    assert y.endswith("30") == (i == 0)
    for k in range(3):
        assert step(phase(i, k)) == phase((i+1) % 22, k + (5 if i == 21 else 0))
print("OK")
```

## 2. Lengths, step counts and the scope of the result

The first visits to lengths 1,589 through 1,593 occur at steps 0, 1, 3, 5 and 7.
For $D=1594+10q+r$ with $q\ge0$ and $0\le r<10$, the first
visit to length $D$ occurs at step $22q+t_r$.

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t_r$ | 9 | 11 | 13 | 14 | 17 | 21 | 23 | 24 | 25 | 28 |

For instance the seed first has 1,600 digits after 23 steps and 1,622 digits
after 69 steps. Its length $d(t)$ satisfies $d(t+22)=d(t)+10$ for every
$t\ge7$. This threshold is sharp. At $t=6$ the gain is 11.
The [two starts](../results/quinary_heads.txt) $a,b$ satisfy $b<a$. Their aligned orbits
first meet at steps 29 and 30. At steps 32 and 33 they both reach step 32 of the
[earlier 1,590-digit orbit](../results/quinary_span.txt). The second start
therefore reaches $W(0)$ at step 70. [Lean](../formal/QuinaryHeads.lean)
proves the common point and identifies all positive-time widths of $a$
with the [earlier schedule](../formal/QuinarySpanTimes.lean).
For $b$ the first visit to each length above 1,589 comes one step later.
The [1,592-digit orbit](quinary-basin.md) has a different schedule.

**Why larger lengths always occur.** In any base $b$, suppose $b\le 2^k$.
As long as an addition does not increase the length, the sum of the first
and last digits is less than $b$. It becomes the new units digit and
the new leading digit is at least as large. Thus the sum at least doubles.
It starts at 1 or more, so each group of $k+1$ additions gains at least one
digit. No step gains more than one. A strictly palindrome-free orbit
starting at $D$ digits therefore supplies an $E$-digit example within
$(k+1)(E-D)$ steps for every $E\ge D$.

The [same proof](../formal/WidthRay.lean) works for $E>D$ if only the
initial value is allowed to be a palindrome. The first addition always
produces a strict example. In every base with examples, the minimum
lengths under the two conventions differ by at most one.

**22 is the shortest possible return** in the
[model with any number of growing words](word-exterior.md). This
optimality concerns the recurring part only. It uses separate
finite exclusions. Existence does not depend on those exclusions.

The [orbit counts](quinary-orbits.md) distinguish seeds that
never meet, even with different iteration counts. The
[preimage counts](quinary-mass.md) allow merging. Even at exactly 1,589 digits, more than $3.50\times10^{545}$ strict examples have no predecessor.

Exactly $2^{525}3^{205}5^{153}$ positive integers reach [the first output of the earlier 1,595-digit seed](quinary-fibers.md)
in a positive number of steps. All of them are 1,595-digit strict Lychrel numbers.
They reach the target in one step and have no predecessors themselves.

## 3. Reproduce the results

The [69- and 70-step proofs](../formal/QuinaryHeads.lean) have a
[dual-kernel report](../results/quinary_heads_lean.json). To reproduce the search, start
at step 30 of the [1,592-digit orbit](quinary-basin.md) and request the
[reverse sequence of length changes](../results/quinary_heads.json).
Each prefix must produce a valid ancestor by direct forward addition.
Only the last two are needed here.

The [1,595-digit seed](../results/quinary_short.txt) has a
[58-step proof](../formal/QuinaryShort.lean), an [integer replay](../results/quinary_short.json)
and a [dual-kernel report](../results/quinary_short_lean.json).
The [first Lean proof](../formal/Quinary.lean) covers all eight
families. The [separate 1,611-digit entrance](../formal/QuinaryEntrance.lean)
uses the [two-parameter orbit](../formal/QuinaryOrbit.lean).
[Its 23 steps](../formal/QuinaryLead.lean) are checked as exact
word identities, including both insertion parameters. The
[replay record](../results/quinary_entrance_lean.json) includes
a negative test with a modified proof.

```sh
python3 -B -I scripts/quinary.py
python3 -B -I scripts/quinary_loop.py
python3 -B -I scripts/quinary_entrance.py
python3 -B -I scripts/quinary_short.py
python3 -B -I scripts/quinary_span.py
python3 -B -I scripts/quinary_heads.py
xmake quinary_entrance
python3 -B -I scripts/quinary_entrance.py --search
python3 -B -I scripts/quinary_short.py --search
python3 -B -I scripts/quinary_span.py --search
python3 -B -I scripts/quinary_heads.py --search
```

Add `--lean` to any Python command to rebuild and replay the
corresponding proofs. For the 1,611-digit family the C++ [backward search](../scripts/quinary_entrance.cpp)
keeps the first and last 623 digits of each prescribed phase and
solves for preceding centers by their opposite sums. Python
independently adds each returned witness forward. This restricted
search makes no claim about other ways of entering the orbit.

To find the shorter example the same executable starts with 615 digits
fixed at each end. At each backward step from the 18th, it releases one
pair, retaining only its sum. This preserves its contribution to the
next addition. The search keeps at most 26,100 distinct continuations
per positive remaining width. This pruning can lose solutions.
[Python](../scripts/quinary_short.py) checks every returned ancestor by
forward addition. Only the final digits and the proven returning family
are needed for the existence proof.
