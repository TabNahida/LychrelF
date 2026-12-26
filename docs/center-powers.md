# Shortest returns in bases 1446, 1794 and 3702

**English** · [简体中文](center-powers.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In base **1446** the shortest growing-word return takes **ten** additions. In bases **1794** and **3702** it takes **eight**. In each base we give an explicit Lychrel number at every length from the first width below. Both eight-step examples produce two trajectories that never meet.

## 1. Three numbers and how they grow

Read a [line](../results/center_powers.txt) as a list of base-$b$ digits written in decimal, most significant first. Split it into $X,C,Y$ with both ends of length $w$. Superscripts on digits indicate repetitions. With $T_b$ denoting reverse-and-add, all three rows satisfy

```math
W(k)=X\,a^k C\,(b-1-a)^k Y,\qquad T_b^p(W(k))=W(k+h)\quad(k\ge0).
```

| Line | Base | Digits | $w$ | $a$ | $p$ | $h$ | Growth schedule |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 1446 | 464 | 71 | 1445 | 10 | 1 | `0000100001` |
| 2 | 1794 | 4,012 | 853 | 0 | 8 | 2 | `01010101` |
| 3 | 3702 | 5,552 | 632 | 0 | 8 | 2 | `01010101` |

The [phase data](../results/center_powers.json) and the [quadratic identity](short-cycles.md) check every $k$ at once. The first unequal opposite pair in base 1446 is at positions 1, 2, 1, 3, 1, repeated twice. In the other two bases it is always at position 1. These are fixed digits, so every phase avoids a palindrome, including the starting number. The length is unbounded and increases by at most one each step.

For the eight-step rows, $W(0)$ and $W(1)$ never meet, even at different times. Equality forces the next growth bits to agree. The difference in starting lengths then requires a lead of four steps by the first orbit. Continue to phase zero on the other. The two centers compared in the [four-step test](short-cycles.md#3-why-the-eight-steps-do-not-split-into-two-identical-rounds) differ at zero-based offset 7 in base 1794 (950 versus 951) and 13 in base 3702 (1362 versus 1363). The discrepancy persists under any common padding.

The search keeps the exterior schedule short while allowing the center a longer period. Partition time into equal groups, each starting with a low shift and containing a high shift. The [center solver](../scripts/center_powers.cpp) stores one representative per cyclic rotation of the groups. It records the rotation on each predecessor edge, so the whole path can be reconstructed. The separate [integer check](../scripts/center_powers.py) needs no search path.

## 2. A common classification through seven steps

For the lower bounds allow **any** number of growing words, unbounded fixed pieces, arbitrary positive $h$ and even palindromes. The identity below is required only for sufficiently large $k$. Taking a progression of parameters absorbs $h$ into the blocks, so we may set $h=1$.

```math
W(k)=X_0U_1^kX_1\cdots U_m^k X_m,\qquad T_b^p W(k)=W(k+h).
```

Among bases 2 through 100,001, exactly **182** admit such a return in at most seven steps. Of these, **29** are odd. The table counts bases by their **least** length. The only overlap before taking minima is the four three-step cases, each of which of course works in six steps too.

| Least length | Bases | Number |
|---:|---|---:|
| 3 | 3921, 9213, 20189, 34742 | 4 |
| 4 | [Full list](../results/center_minima.json) | 165 |
| 6 | 4, 11, 17, 77, 197, 668, 1172, 6022, 10113, 11908, 26083, 33473 | 12 |
| 7 | 295 | 1 |

Combine the [three-step census](one-run-period-three.md), the [four-, five- and seven-step exclusions](word-returns.md) and the [six-step classification](six-returns.md). These settle the minima for bases 1794 and 3702, and for all [eight earlier examples](short-cycles.md). In base 1446 there are two more lengths to exclude.

## 3. Base 1446, eight and nine steps

The [exterior argument](word-exterior.md) gives arbitrarily deep matches at both ends. The number of overflows $g$ is the total width of the inserted words and satisfies $1\le g\le p/2$. Test every binary schedule up to rotation. For nine steps all 29 graphs are trees with 14,317 vertices in total. The greatest depth is 87 for `001001001`. In eight steps 21 trees have just 35 vertices and depth at most three. Only `01010101` remains, so $g=4$.

### One block of four digits

Put $n=b-1=1445$. If $D$ is the digit sum of the block and $E$ that of all fixed pieces, then $255D\equiv0$ and $255E\equiv D$ modulo $n$. Thus $85\mid D$. In the periodic interior choose a phase before an ordinary step with even total length. Such a choice exists because every second addition changes parity. Align the cut so that reflection of the four residues sends $i$ to $3-i$. The four sums have the form $(a,D-a,D-a,a)$.

A constant sum gives a constant output deep in a single repeated word. For a nonconstant profile the cyclic carry is unique. Add all four columns with this carry and update reflection from $j-i$ to $j+1-i$ on every overflow, modulo four. Keep the initial cut only if the sums return after eight steps. Eight cuts remain. Two calculations agree on every one, one using column carries and the other reducing the weighted sum modulo $b^4-1$.

### Multiple blocks

In a long strip near the outside the two repeating words have combined width at most four. Periods dividing two [collapse](periodic-bulk-dynamics.md). Indeed with alternating sums the two carry directions see the same neighbors. On an overflow the two outputs are shifted by one relative to each other, giving constant sums. A constant sum of $n$ can let the two directions choose different carries, still giving constant streams.

The remaining possibility is one constant digit $d$ opposite a nonconstant triple. The [coprimality obstruction](coprime-overlap.md) now excludes this in all bases. Here is also a direct argument for base 1446. Look at the last addition producing the constant side. Number the columns cyclically in the direction of its carry. With input sums $q_i$ and incoming bits $e_i$,

```math
q_i=d+b e_{i+1}-e_i .
```

Constant bits give constant outputs. Varying bits require $0<d<n$, since a transition between 0 and 1 would otherwise violate $0\le q_i\le2n$. Then $q_i<n$ if $e_{i+1}=0$, and $q_i>n$ otherwise. Hence the outgoing carry on the opposite side is also $e_{i+1}$. Its output is $d+e_{i+2}-e_i$ up to a cyclic shift and reversal. The triple therefore has sum $3d$ and the total added sum is $4d$. The same congruence gives $85\mid d$.

Start the eight steps with pair sums $2d+\delta_i$, where $\sum_i\delta_i=0$ and $|\delta_i|\le1$. The reference digit doubles modulo $n$ at each step. It stays a nonzero multiple of 85. Thus twice the reference digit stays at least 85 from the carry threshold $n$. On an ordinary step the errors double. On an overflow each new error is a sum of two different old coordinates, hence the negative of the third. There are only four ordinary steps, so the errors never exceed 16 and no carry can change. Every nonconstant input error produces **two** nonconstant output streams and a nonconstant next error. Returning to a constant side is impossible.

### Reachability

The [constant-stream reduction](paired-short.md) leaves equal digits or complementary extremes. Equal digits satisfy $255d\equiv0\pmod n$, giving 86 candidates. For complementary extremes try all 256 carry words. Search backwards from every candidate cut using two independent predecessor formulas. Check each whole predecessor set for equality, and each record against all legal first pairs. No first pair is reached.

| Interior | Target cuts | Distinct inverse records |
|---|---:|---:|
| Period four | 8 | 604 |
| Equal constants | 86 | 661,774 |
| Opposite extremes | 256 | 8,188 |

## 4. Verification

[Lean and Nanoda](../results/center_powers_lean.json) verify the three explicit strict Lychrel statements. The shortest lengths use the mathematical reductions and the [C++ checks](../scripts/center_minima.cpp), with [Python](../scripts/center_minima.py) checking the four-digit targets and combining the earlier censuses. The first two commands read the saved results. Repeating the center search requires several GiB of memory. The proofs do not assert minimal starting integers or rule out other types of orbit.

```sh
python3 -B -I scripts/center_powers.py
python3 -B -I scripts/center_minima.py
xmake -b center_powers
xmake -b center_minima
python3 -B -I scripts/center_powers.py --search --lean --keep build/centers
python3 -B -I scripts/center_minima.py --search
```
