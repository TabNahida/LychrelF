# All the decimal records with twelve visits in the first 53 steps

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Use canonical decimal expansions and positive inputs. Write `T(n)=n+reverse(n)`.
Continue after every palindrome. Let `H(n,t)` count palindromic outputs at
times 1 through `t` and let `H0(n,t)` also count the starting term.

## The criterion

Call a palindrome a placement if its only nonzero digits are the ones in
copies of `10001`. One copy touches each end, the starts of consecutive
copies have distance 24 or at least 26, and there are no other digits
except zeros. A single copy is allowed. Equivalently the list of distances
reads the same forwards and backwards, with entries from `{24,26,27,…}`.

* `H(n,53)=12` holds exactly when `T(n)` is a placement.
* `H0(n,52)=12` holds exactly when `n` is a placement.
* Both are possible at exactly the widths 5, 29 and every width from 31
  onward. At width 5 the respective starting terms are 10000 and 10001.
  At width 29 the two blocks have **19** zeros between them.
  Width 30 would require a start-to-start distance of 25, or 20 zeros
  between the two copies. This spacing is excluded.

The universal upper bounds, the first possible times and attainment at
every width from 31 are proved in Lean in [the record appendix](../appendix-peaks/README.md).
The [time certificate](../appendix-exact/README.md) and the
[spatial proof](../appendix-strip/README.md) now prove both
equivalences in Lean. This chapter preserves the independent C++
and Python derivation. Width exclusions, the generating functions and
the numerical enumeration below are separate arguments. All examples
here eventually hit a palindrome.

## 1. Fix the times

Let `q[j]` be the sum of the two digits at offset `j` from the low and
high ends of the current number. Continue this list with zeros after its
true length. For each prefix length `k`, an output is determined at both
ends by this prefix and one incoming carry from the unknown interior at
the high end. Allow both choices even if the two ends overlap. In
particular, every real orbit has a path in this relaxation. Score one
mark when all `k` output pairs agree. Every true visit is marked.

The twelve prices in `../appendix-peaks/prices.txt` bound the number
of steps necessary for `r` further marks at depth 18. The verifier pins
that file by SHA-256. For a prefix within the trie, use the maximum price
of the descendants. For a word extending a leaf use that leaf. With `t`
steps remaining discard states with `t + price[r] < 53`. At depths below
18 this pruning only needs to preserve trajectories from actual records.
The marks seen so far are at least the visits so far, hence the remaining
visit requirement has only been weakened. If twelve marks have already
occurred the test succeeds immediately. At depth 18 the price inequality
also holds for every path of the relaxation. After a leaf of length
`k≤18`, a mark at length 18 implies a mark at length `k`, and the next
price at depth 18 is bounded by the matching trie branch.

Starting from the empty word, extend by every digit sum in `0..18`
(exclude zero at the leading position). Keep every candidate passing the
test. The 18 level sizes are

```text
10 89 721 3225 6065 5021 1807 515 157 28 18 12 10 7 8 7 5 5
```

At depth 18 the four Boolean masks record possible mark, possible
nonmark, possible growth and possible nongrowth over all successful
paths. The alternatives are disjoint and cover every step. Twelve marks
cannot occur earlier than step 53, and a real record must realize all
twelve. The schedule is forced.

| Event | Steps |
|---|---|
| Visit | 1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18, 53 |
| New digit | 5, 7, 9, 13, 15, 17, 20, 23, 25, 27, 29, 31, 33, 35, 38, 40, 42, 45, 48, 50, 52 |

All five surviving initial sum words have ones at offsets 0 and 4.
They may have one further one at an offset in 14 through 17.
The following spatial test resolves the whole word, at any length.

For `H0(n,52)=12` the initial term must itself be palindromic, since
there can be at most eleven later visits by step 52. Put its digits on
the first input row as virtual symmetric pair sums. No carry is needed,
so the first virtual output is exactly `n`. All arguments about prefixes
and subsequent additions still apply. The same price argument covers
this first edge.

Whenever an addition without growth produces a palindrome, all carries
vanish. Indeed, write `c[j]` for the low input carry at digit `j` of a
word of width `N`, with `c[0]=c[N]=0`. Equal output digits and symmetric
pair sums give `c[j]=c[N-1-j]` by reduction modulo 10. The outgoing
carries then give `c[j+1]=c[N-j]`. In particular `c[1]=0` and
`c[j+1]=c[j-1]` for `1≤j<N`. Apply this to each of the first four
steps. The first output `P` is the initial sum word, and three further
carry-free doublings force each digit of `P` to be 0 or 1.

## 2. Cut across the 53 additions

The remaining input is a finite symmetric binary word followed by
infinitely many zeros. Work from the outer ends towards increasing
offsets, continuing past the middle and past the true width. At an
offset a boundary stores one triple per time step. For a fixed step
write the current triple as `(c,h,y)`. Here `c` is the low incoming carry,
`h` the high outgoing carry, and `y` the preceding high output digit
before a shift (zero when the width stays fixed). At the current offset
let `q` denote the pair sum and choose the high carry `e` arriving from
the next offset. If `δ` is the required growth bit, use the following rule.

```text
c', x  = divmod(q+c, 10)
h,  v  = divmod(q+e, 10)       # require the stored h
u      = y if δ else v
q_next = x+u
exit   = (c', e, v if δ else 0)
```

Require `x=u` at visits. Omitting the inequality test on nonvisits
preserves all necessary paths. For real inputs the two carry streams are
the usual digit carries in opposite directions. Padding does not change
them. An overflow inserts a leading 1 and shifts the high stream by one,
including the final output digit beyond the old length.

There are three proposed boundaries.

* `A` stores `(0,δ,δ)` on all 53 steps. This is the true outer boundary.
* `B` agrees with `A` except at steps 50, 51 and 52, where its triples
  are `(1,1,8)`, `(1,1,0)` and `(1,1,1)`.
* `Z` stores 53 zero triples.

At `A` or `B` the next input bit is 1. At `Z` it is 0. Each rule below
consumes the stated string and inspects the next unconsumed bit.

| Current boundary | String consumed | Next bit | Next boundary |
|---|---|---|---|
| A or B | `10001` and 19 zeros | 1 | B |
| A or B | `10001` and 21 zeros | 1 | A |
| A or B | `10001` and 21 zeros | 0 | Z |
| Z | `0` | 1 | A |
| Z | `0` | 0 | Z |

The three files `boundary0.txt`, `boundary1.txt`, `boundary2.txt` certify
necessity at `A,B,Z` in order. Each line contains a prefix (`a=0,b=1`),
a proposed destination (`0=A,1=B,2=Z,3` for no rule yet), and a status.
Status 2 splits into both next bits. Status 0 proves impossibility.
Status 1 proves existence of a relaxed path and that **every** such
path passes the stated cut with all 53 exit triples correct. For a
prefix of length `k`, allow an arbitrary incoming high carry at the far
edge on each of 53 rows. Sweep that row using the left boundary, keeping
only the required matches. Track any discrepancy at the proposed cut.
The C++ solver memoizes a backward existential test. Python propagates
sets of origins forward, tagging every path that ever disagrees. It uses
integer place values for carries and independently verifies both children
of every split.

| Start | Rows | Split | Impossible | Forced | Maximum depth |
|---|---:|---:|---:|---:|---:|
| A | 390 | 194 | 187 | 9 | 45 |
| B | 390 | 194 | 187 | 9 | 45 |
| Z | 86 | 42 | 36 | 8 | 21 |

An actual record starts at `A` with a one. By exhaustion it must take
a listed transition, and every transition consumes at least one bit.
Iteration covers the entire word. A last block can use the trailing zero
padding. The first and last nonzero digits are at the two ends of `P`,
so this is precisely the required placement condition.

For the converse, `bridge` verifies each of the eight allowed transitions
across the entire time strip. It supplies the prescribed high carry at
the exit, checks all required equalities, and checks the exit boundary.
Concatenate these strips for any allowed placement, finishing with an
infinite string of `Z→Z` steps. The low carry starts at zero and the
high carry is eventually zero. Thus the two sweeps are unique and give
the actual additions on a symmetric starting word, by induction on
time. All twelve visits occur. The upper bound precludes any extra visit.
This proves the inclusive result directly. Applying it to `P=T(n)`
gives the positive-time result, since `H(n,53)=H0(T(n),52)`.

## 3. Count and replay

With `r` blocks the placement has `r` opposing pairs of ones and a zero
centre if odd. A positive-time preimage must have the same width and no
carry at step 1 by the necessity proof. Exactly one end of each such
pair supplies its one, and the outer pair has its one on the high side.
All other digits vanish. This gives exactly `2^(r−1)` distinct inputs.
Each placement supplies just one input under the inclusive convention.

Put $D(z)=z^{24}+z^{26}/(1-z)$. The generating function by width is

```math
F_c(z)=\frac{z^5(1+cD(z))}{1-c^2D(z^2)}.
```

Use `c=2` for positive time and `c=1` when counting the initial term.
Choose either no central gap or one central gap, then surround it by
mirrored pairs of gaps. This counts every palindromic gap list once.

`placements.cpp` replays 387,688 placements through width 256 and checks
every one of 1,000,307 preimages through width 200. The coefficients in
`counts.csv` are also checked by a recurrence. At width 256 the two
counts are 2,494,850 and 14,350. A third calculation in
[the paired-order appendix](../appendix-paired/README.md) counts words
accepted by a 26-state automaton.

```sh
python3 -I -B verify_classification.py --saved
python3 -I -B verify_classification.py --parallel
```

Use the first command to verify the saved certificates independently.
The second also regenerates the three native results with GCC and Clang
with undefined-behaviour checks on the latter. Verify the pinned prices
using `../appendix-peaks/verify_prices.py`. The search level tables,
small-width cross-checks, hashes and negative controls are in
`equality.json`. No online lookup is needed.
