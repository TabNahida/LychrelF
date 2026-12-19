# Independent review of finite-middle binary compatibility

## Verdict and a depth-domain qualification

The main results in [the compatibility package](binary-return-compatibility.md)
are correct: the finite-middle recurrence is necessary and sufficient for
a specified finite local walk, the four-step reset has actual nonpalindromic
realizations at every exterior width at least three, and the saved integer
trajectory supplies actual normalized returns whose zero-buffer depth
stays equal or decreases. None of these results proves infinite recurrence
or a Lychrel number.

One qualification is needed for the generic depth description in Section 6
of the owner note. The statement that the depth is equivalently the largest
disjoint endpoint width whose low block is literally 6 requires depth at
least three. The helper accepts, for example, 14 and 62 and returns depth
two, where a low block cannot contain the integer 6. At such shallow
widths its arithmetic formula still defines a radial-prefix matching
depth, with the low reference truncated modulo the width; it is not the
literal-width characterization stated there. All saved normalized-return
witnesses have depth at least seven, so this qualification changes none
of the package's substantive results. The frozen owner files were left
unchanged.

This review read the proof, module, producer, independent validator,
tests, reports, and the preceding local-return construction. Its new
script uses full binary-word reversal and exact integer addition. It
does not import the owner arithmetic or the owner's validator. The
complete 21,142-case one-step test remains existing evidence; this
review adds focused checks described below.

## 1. Deriving the iff statement without losing a bit

For a fixed exterior width w, put `B=2^w` and `C=2^m`, and write

```text
n = Y*B*C + M*B + X,
0 <= X < B, B/2 <= Y < B, 0 <= M < C.
```

The leading bound on Y makes the full numeral length exactly `2w+m`.
Reversing this full word exchanges the endpoint blocks and reverses
the middle at width m, including any leading zeroes. Column addition
therefore first produces `X'=X+R_w(Y)-alpha*B`, then
`U=M+R_m(M)+alpha-h*C`, and finally
`H=Y+R_w(X)+h`. All three incoming and outgoing carries are determined
by these arithmetic expressions. In particular, for m=0 the middle is
empty and h equals alpha.

Before handling the high overflow the sum is exactly

```text
H*B*C + U*B + X'.
```

If `H < B`, the new high block is H and the middle remains width m.
If `H >= B`, write `H=2Y'+e`. The same sum becomes

```text
Y'*B*(2C) + (e*C+U)*B + X'.
```

This proves both the growth `m'=m+1` and the inserted bit e. The
width must increase even if e is zero. Since `H <= 2B-1`, no second
overflow bit can arise. Since `Y >= B/2` and the high summands are
nonnegative, the new high block is still leading in either case.

For a valid prescribed local walk, agreement of the computed h fixes
H, the overflow, and both target blocks. Induction on its finite steps
proves sufficiency. The unique column decomposition proves necessity.
This is an iff for a *chosen* finite initial middle; it is not a
decision procedure quantifying over every possible middle length.
It also does not say that every arbitrary local carry assignment is
realizable. The full integer itself strictly increases at each addition.

The palindrome condition is separate. The endpoint words must reverse
to each other, and the middle must equal its width-m reversal. Keeping
the middle width is necessary for this condition as well as for the
next arithmetic step.

## 2. Uniform four-step reset

Let `B=2^w` with w at least three. The elementary reversal identities

```text
R_w(3B/4-1)=B-3,
R_w(B-3)=3B/4-1,
R_w(3B/4)=3,
R_w(3)=3B/4
```

hold throughout that range, including w=3. They give the endpoint
sequence

```text
(0,3B/4-1), (B-3,3B/4), (0,3B/4),
(3,3B/4), (6,3B/4).
```

For initial middle `1111`, the exact middle sums are 30, 22, 18,
and 27, yielding values 14, 6, 18, 27 at widths 4, 5, 5, 6.
The high carry sequence is `1,1,0,0`, and the overflow sequence is
`0,1,0,1`. Both inserted bits are zero. These calculations are uniform
in B; sampling several widths is only a transcription check.

At the first, second, third, and fifth displayed endpoint states the
endpoint equality required for a palindrome fails. At the remaining
state `(3,3B/4)`, the width-five middle is `10010`, not its reversal
`01001`. This proves absence of a palindrome at the start and all four
outputs for every w at least three. The alternative middle `11`
does yield a palindrome at the third output, as the owner records.

The review independently checks both families at nine further widths,
including width 257. None of these finite controls is used to replace
the uniform argument.

## 3. Whole return and the failed immediate repetition

The initial integer 201487878 decomposes at width seven as

```text
1100000 | 00010011101100 | 0000110.
```

Full binary reversal and addition reconstruct the complete 24-step
word `DADADD A^6`, its prescribed incoming carries, its sixteen numeral
length increases, and the final integer 13194577772550. At that point
the same endpoint blocks `(6,96)` surround middle value 3423744 at
width thirty. All intermediate integers are nonpalindromic.

The minimum-middle search is exhaustive only over the fixed prescribed
width-seven walk. It tests every value at lengths zero through thirteen,
then values zero through 1260 at length fourteen. The exact total is
`(2^14-1)+1261=17644`. The review independently repeats these checks
using full integers and confirms the first witness and the saved failure
histogram. It does not extrapolate that minimum to other local walks.

An attempted second traversal uses the evolved middle. At raw step
index 21, its current integer is 216997828148650365, with middle
6445672147394 at width 44. Direct integer column sums give incoming
high carry zero, while the prescribed walk requires one. Thus this
specific witness cannot immediately repeat that carry walk. The result
does not exclude a different initial middle, another continuation, or
infinitely many changing gaps.

## 4. True normalized depth decreases in an actual trajectory

The review recomputes all 4,096 integer additions and all raw overflow
indicators. In particular, it checks the second overflow of **every**
pair in the first eighteen normalized segments, not just the optional
first overflow. Each second overflow is one. Consequently those segments
really have the asserted raw words, without an implicit assumption about
the other half of each pair.

For the two depth counterexamples, both complete raw words are

```text
110111011111 (01)^16.
```

The endpoints at pairs 12 and 34 have lengths 44 and 70 and common
depth fifteen. The endpoints at pairs 84 and 106 have lengths 128 and
154 and depths seventeen and fifteen. The review computes these depths
directly by finding the largest disjoint width at least three for which
the extracted low block equals 6 and the high block equals
`3*2^(width-2)`. It agrees with all saved endpoint-depth formulas.
Thus the decrease is a property of the actual integers, rather than a
loss of precision in a fixed-width projection.

At the next proposed segment beginning at pair 508, the first four
pair letters are `D A D D`, so the normalized prefix first fails at
pair 511, raw addition 1023. This failure and the later finite window
are both retained. No palindrome occurs through addition 4096, where
the integer has 2374 bits; this remains a finite observation.

These actual segments refute unconditional strict increase and
unconditional nondecrease of depth at every return. They do not refute
a statement with additional dynamical hypotheses or one restricted to
an eventual infinite normalized tail.

## 5. Evidence boundaries and reproduction

The initial-middle criterion and uniform reset are all-width arithmetic
statements. The whole width-seven return and the depth changes are exact
finite witnesses. Minimum-middle claims apply only to the explicitly
enumerated finite search. Historical negative searches at exterior
widths eight through twelve were not rerun in this review and are not
dependencies of its conclusions.

```bash
python3 scripts/review_binary_return_compatibility.py
```

The new result binds the reviewed reports and sources, this document,
and the review script. Source hashes audit provenance; the mathematical
arguments and direct arithmetic checks establish the conclusions.
