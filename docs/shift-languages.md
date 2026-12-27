# All shifts in three families of bases

**English** · [简体中文](shift-languages.zh-CN.md) · [Topic index](topics.md)

Fix a delay $p$. We count positive $D$-digit integers $x$ satisfying $T_b^p(x)=bx$, with the actual digits reversed at each step. The following classification holds for **all widths and all indicated delays**. A different delay in the same base is a separate question.

```math
m=2^{p-1},\qquad b=c\,m(2m+1)/2-1.
```

| Factor $c$ | Delays | First bases | All possible widths | Palindrome times $0\le i<p$ | Count at $D=200$ |
|---|---|---|---|---|---:|
| $1$ | $p\ge3$ | 17, 67, 263, 1039 | 5, 6, 8 and all $D\ge10$ | 1 only | 7,745,743,850,155,768 |
| $3$ | $p=2$ or $p\ge4$ | 14, 203, 791, 3119 | all $D\ge7$ | none | 109,461,497,917,277,584,513 |
| $3$ | $p=3$ | 53 | all $D\ge7$ | none | 207,354,627,214,933,427,870 |
| $m+3$ | $p\ge3$ | 125, 747, 5015, 36399 | all $D\ge12$ | none | 8,299,012,941 |

The first two rows extend the [five-digit](short-shifts.md) and [seven-digit](nonzero-shifts.md) constructions to all solutions. In the last row an explicit [six-digit block and its complement](complement-packets.md) generate exactly the solutions. Every row has [unique recovery from either half and sharp rank bounds](shift-rank.md). These are finite-time statements. They do not settle what happens after the shift.

## Compressing the carry test

Use the [cut graph](visit-search.md) of the two ends. At a state $(h,l,A,F,u,v)$, try the two possible final carries $U,V$ separately, giving four choices. At the next state $(H,L,C,E,U,V)$ the sum before the last addition and the new leading-side digit satisfy

```math
y=l-v+bV,\qquad H=y-bu+U.
```

Discard any impossible sum or digit. Write $x_0=h+L$. The four codes record the first $p-1$ additions in chronological order, earliest bit first. Whenever the following conditions hold, all those additions are legal **if and only if** the two equations on the right hold, with all codes below $m$ and both sums in range.

```math
m-2\le y\le 2b-m,\quad y\ne b-1
\quad\Longrightarrow\quad
\begin{cases}
E=A,\\
mx_0+C=y+2bA-F.
\end{cases}
```

The implication displays when to apply the test. For necessity, a first discrepancy of the two outgoing carries forces the sum to $b-1$. Following that discrepancy through the remaining additions confines the final sum to $y=b-1$, $2y+4\le m$ or $4b\le2y+m$. For sufficiency, remove the last bit of each code. The bounds on $y$ place the preceding sum in the corresponding interval for $m/2$, so induction rebuilds the two legal digits at each step. [CarryInterior.lean](../formal/CarryInterior.lean) proves both directions.

Thus one Euclidean division determines $x_0,C$ and hence $L$. Two endpoint cases are also exact. At $y=A=0$ all input digits and codes must vanish. At $y=2b-2$ and $A=m-1$ they must all be maximal. The program fails if a potentially valid transition in a symbolic graph lies outside the proved regions.

## Covering infinitely many bases

For $c=1,3,m+3$ start the symbolic graphs at $m_0=4,16,8$ respectively. Write $m=m_0+2n$. Represent digits and carry codes by polynomials with integer coefficients. Long division by $m$ fixes all terms of positive degree in the quotient. Choose the constant term at $n=0$. Verify the identity and the two remainder bounds coefficient by coefficient for every $n\ge0$. Check that distinct digit labels and distinct codes never coincide. This proves that all admissible powers of two give the certified graph. For the three smaller cases, use bitwise inversion directly.

Start at $(1,0,0,0,1,0)$ and retain exactly the reachable states whose reflections are also reachable. Reflection swaps the two entries of each adjacent pair and reverses paths. The table gives vertices and directed edges before and after this restriction.

| $c$ | $p$ | Reachable | Retained |
|---|---|---:|---:|
| $1$ | $\ge3$ | 32 / 42 | 16 / 24 |
| $3$ | 2 | 48 / 72 | 36 / 60 |
| $3$ | 3 | 148 / 220 | 92 / 144 |
| $3$ | $\ge4$ | 56 / 84 | 36 / 60 |
| $m+3$ | $\ge3$ | 36 / 44 | 18 / 24 |

On every first edge $C=m/2-1$. Hence steps 2 through $p-1$ have a carry. The last input digit is $\lfloor b/m\rfloor-1$, always different from 1. For $c=1$ all retained codes have zero first bit. In the other cases, deleting states with the top bit of $A$ set disconnects the start from its reflection. The [carry criterion for palindromes](visit-search.md) gives the times in the first table.

The [classifier](../scripts/shift_languages.py) also reconstructs the graphs one addition at a time through $p=12$. The [state tables](../results/shift_languages.json) record the transitions and the polynomials needed for larger bases. The [kernel report](../results/shift_languages_lean.json) covers the carry lemmas, the general packet construction and cubic existence. The graph enumeration, counts and ranks are checked separately by Python.

```sh
python3 scripts/shift_languages.py
python3 scripts/shift_languages.py --lean
python3 -m unittest tests.test_shift_languages
```
