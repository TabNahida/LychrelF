# Sharp decimal end matches through 52 steps

**English** · [简体中文](decimal-exterior.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** After 34 decimal reverse-and-add steps an integer can recover **21,144 digits at each end**. One more digit is impossible at that spacing. Here are all the sharp bounds through 52 steps. At 48 steps the match can be arbitrarily long, but it stops at **412** if the width grows on neither of the two exceptional schedules.

## 1. Reading the table

Let $T$ denote decimal reverse-and-add, continued at palindromes. Use the usual digit string of a positive integer. Number the digits inward from each end, starting at zero. Write $q_j$ for the sum of the two digits at position $j$. Let $D$ be the greatest depth $d$ for which some $x$ with at least $d$ digits satisfies

```math
q_j(x)=q_j(T^p(x))\qquad (0\le j<d).
```

The two ends may overlap. Every positive finite maximum is attained even with disjoint ends, **the actual digits unchanged** at both ends and **no palindrome** at times zero through $p$. So all four choices of comparing sums or digits and allowing or forbidding overlap give the same maxima.

The symbol ∞ means there is no finite upper bound when the starting integer may vary. The number in parentheses gives the exact maximum after excluding the following schedules. Read a 1 for an addition gaining one digit and a 0 otherwise. Exclude all rotations of repetitions of any of these **whole blocks** of length dividing $p$.

`01010101` · `00001110001` · `000100010001`

| $p$ | $D$ | $p$ | $D$ | $p$ | $D$ | $p$ | $D$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 14 | 54 | 27 | 254 | 40 | ∞ (227) |
| 2 | 2 | 15 | 16 | 28 | 111 | 41 | 118 |
| 3 | 2 | 16 | ∞ (42) | 29 | 434 | 42 | 2785 |
| 4 | 5 | 17 | 21 | 30 | 173 | 43 | 128 |
| 5 | 4 | 18 | 56 | 31 | 61 | 44 | ∞ (1158) |
| 6 | 2 | 19 | 30 | 32 | ∞ (294) | 45 | 357 |
| 7 | 8 | 20 | 47 | 33 | ∞ (121) | 46 | 819 |
| 8 | ∞ (12) | 21 | 111 | 34 | 21144 | 47 | 761 |
| 9 | 16 | 22 | ∞ (54) | 35 | 176 | 48 | ∞ (412) |
| 10 | 5 | 23 | 65 | 36 | ∞ (493) | 49 | 260 |
| 11 | ∞ (44) | 24 | ∞ (42) | 37 | 250 | 50 | 552 |
| 12 | ∞ (23) | 25 | 62 | 38 | 165 | 51 | 1300 |
| 13 | 8 | 26 | 29 | 39 | 148 | 52 | 1742 |

The [8- and 12-step constructions](decimal-ends.md) and the [11-step construction](end-recurrence.md) give arbitrarily deep digit matches at the indicated multiples. Consequently the [sharp threshold through step 47](decimal-depth.md) still works through **52**. A match of 21,145 pairs is possible precisely at multiples of 8, 11 or 12 in this range. Only the spacing of [34 steps](../results/decimal_21144.txt) needs a cutoff above 2,786. This is a finite-time statement. In particular, it does not extend the [exclusion of growing word families](decimal-circuits.md) at the exceptional schedules.

The [53-step example](decimal-53.md) recovers 21,276 digits at each end. Thus the threshold of 21,145 already has an additional spacing one step beyond the table.

## 2. How often can a pattern return?

Fix an ordered tuple of **nine** sums. Among times $0,\ldots,t$ on any one decimal orbit it occurs at most

```math
1+\lfloor t/8\rfloor
```

times, counting only terms with at least nine digits. The same bound holds for a prescribed pair of nine-digit end strings. Indeed the first seven spacings permit depths at most eight. [Repeated 8-step returns](end-recurrence.md) attain the bound for every finite horizon. The pattern itself can be kept fixed as the horizon varies by fixing nine outer digits in that construction. Nine is necessary since the 7-step [witness](../results/decimal_exterior_seeds.txt) repeats eight digits at both ends.

For any one of the finite examples, let $N$ be its initial width. By [copying that trajectory](copy-budget.md) there are at least $10^r$ distinct examples of exactly the same depth at every width given by the next formula, one for each arbitrary $r$-digit middle including leading zeros. Here $r\ge0$.

```math
2N+2\lfloor(3p+10)/5\rfloor+r .
```

## 3. Two reductions

**Overlapping ends.** For an upper bound, take two copies of the original number separated by $2(p+1)$ zeros. While at least one zero on each side remains, addition on the high copy starts with zero carry and determines the same width gain as the original. The low copy has room for any extra digit. At most one zero per side is lost at a step. So the first and last copies follow the original through $p$ with the same growth bits. Any overlapping sum or digit match would give a disjoint match at the same depth.

**Changing the initial split.** With disjoint ends, replace each of the first $d$ input pairs by the corresponding pair at step $p$. Its sum is unchanged, the leading digit is positive and the first reverse-and-add result is unchanged. Hence the entire orbit from step one is unchanged. This gives a literal match with the same initial width. The starting palindrome status might change. [Lean](../formal/ExteriorOrbit.lean) proves this implication for every base. The explicit examples below check palindrome status separately.

## 4. Exhausting the exterior

At the first pair $q$ ranges from 1 to 18. For $q<9$ the next sum is $2q$ or $2q+1$. At $q=9$ it is 18 or 10. For $q>9$ it is $q-9$. There is no fixed point. For each $p$ from 2 to 52 enumerate all closed walks of length $p$, choosing the least rotation of each sum sequence. Different walks can have the same growth bits. [Python](../scripts/decimal_exterior.py) counts them independently by Burnside's lemma, grouping by the number of gains. A rotation by $i$ fixes exactly repetitions of walks of length $\gcd(i,p)$. To count a particular growth schedule separately, apply the same calculation to its stabilizer.

A cut records one state per time step. With growth bit $e$ the remaining middle $X$ of width $w$ changes to a middle $Y$ of width $w+e$. Retain leading zeros. Write $S(X)$ for $X$ plus its reversal at width $w$. With incoming offsets $a,c$ and the next offsets $A,C$, the high and low output digits $y,x$ satisfy the [column equations](paired-periods.md).

```math
\begin{aligned}
Y&=S(X)+a10^w+c,\\
q+10a&=10^e y+A, & q+c&=x+10C, & q'&=x+y,\\
-1&\le A<10^e, &0&\le C\le1 .
\end{aligned}
```

Start with $a=c=0$ and require a nonzero leading digit. Each matched pair adds one row. Its first and last sums in time must agree, so every matched row may be rotated together. The [CUDA scan](../scripts/cuda_exterior.cu) solves the equations in both directions. One chooses the incoming high carry. The other splits the output sum into two digits and solves for the input. A further row is required to have a walk, with arbitrary initial and final sums. This test may discard the very last matched row. Every actual match of depth $d$ keeps at least $d-1$ rows.

There are **989,015,325** outer walks up to rotation, including 20 set aside. Each direction visits **22,187,371,350** retained paths counting all depths with multiplicity. The two runs agree on every layer count and on the entire multiset of [saved cuts](../results/decimal_exterior.txt) at the stopping depths. Hitting a resource limit aborts the search without a verdict.

## 5. Why arbitrary middles are covered

Let $M$ be the finite number in the table, using the parenthesized value when applicable. Test the possibility of $M+1$ matches. The [C++ check](../scripts/decimal_exterior.cpp) and Python both expand the 1,786 saved paths by one **unfiltered** closed row. That gives 40,212 children.

* At $p=20,27,29,32,34,50$ the saved depth is $M-1$. No child admits another closed row. In particular all 127 children at depth 21,144 fail.

* Otherwise the saved depth is $M$. For each child try every time origin. The middle no longer needs to return, so a rotation can affect the answer. A finite middle starts empty, with one digit, or with a pair that can be removed. For empty and one-digit starts compute the entire orbit of the middle directly. For longer starts remove a pair using the column equations **without** requiring the last sum to equal the first. Continue on the resulting cuts, suppressing repeats. Every genuine solution reaches an empty or one-digit start since each removal shortens the initial middle by two.

For pruning, a 30-state test keeps the empty word, the ten single digits and the nineteen possible pair sums for longer words. A transition from a short word is exact until it too must be represented by a pair sum. A surviving walk need not be a solution. C++ tests prefixes forward and Python tests suffixes backward. In total 1,842 choices of phase pass this test at the new boundary.

Four adjacent step pairs can be removed at once. Write $O(a,c)$ for no gain and $H(a,c)$ for a gain. For $c=0,1$ the following blocks cannot act on a finite middle. Test adjacency in linear time order only.

```math
H(9,1)\ O(0,c), \qquad H(-1,0)\ O(-1,c).
```

The short starts fail and the only possible child surviving the 30-state test is the same block. Equivalently, in any base $b$, if $Y$ of width $w+1$ is $(b-1)b^w+S(X)+1$, then $S(Y)\ge b^{w+1}$. Otherwise $Y$ must begin in $b-1$ and end in zero. The outside pair of $X$ must sum to $b-1$, forcing the same situation after removing a pair from each word. Widths zero and one are impossible. Complementing all digits gives the second obstruction. See [the two Lean proofs](../formal/ExteriorBarrier.lean).

After pruning and deduplication, 899 initial cuts lead to **101,510** distinct middle states in total. None admits a short start. The [report](../results/decimal_exterior.json) gives the counts separately for each spacing.

## 6. Checking the result

The [51 starting values](../results/decimal_exterior_seeds.txt) include references to the existing 434- and 21,144-pair examples. [Lean](../formal/DecimalExterior.lean) proves the orbit, agreement and absence of palindromes for each, reusing [the 34-step proof](../formal/DecimalRecord.lean). [Both kernels](../results/decimal_exterior_lean.json) check the exports. Python also checks the first mismatched pair and the gain bits. The upper bounds use exhaustive computation and the arguments above.

The first command uses the saved data and the standard library. The second adds [proof replay](verified/README.md). The native check repeats the last layers on the CPU. Only the last two commands need CUDA. By default, the two frontiers occupy 6 GiB plus device overhead. Adding `--capacity 16777216` reduces the frontier allocation to 2 GiB. The full run has also been checked at this capacity.

```sh
python3 -B -I scripts/decimal_exterior.py
python3 -B -I scripts/decimal_exterior.py --lean
xmake -b decimal_exterior
python3 -B -I scripts/decimal_exterior.py --native
xmake -b cuda_exterior
python3 -B -I scripts/decimal_exterior.py --search --cache build/decimal-exterior
```
