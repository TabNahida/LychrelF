# How many decimal ends can repeat every eight steps?

**English** · [简体中文](decimal-streams.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** At 400 digits there are over $1.36\times10^{171}$ inputs whose **opposite sums alone** certify that steps 0 through **254** avoid palindromes. The proof reads the digits once from both ends. A separate test gives a guarantee through step **260** for every 400-digit input whose original 200 sums really do repeat eight steps later.

These bounds grow linearly with the width. A longer guarantee can require a different input. See also [the 560 insertions and the sharp bounds on consecutive returns](decimal-insertions.md).

The [four-pair refinement](decimal-tails.md) raises 254 to **914** for the same initial sums and 260 to **920** for actual returns. It also identifies a subset protected through step **1,022**. The simpler bounds below explain how to start from just one unknown carry.

## 1. An extendible outside word

In the [paired exterior graph](paired-periods.md), draw one edge per pair of positions from opposite ends. The eight steps close in time on these positions. The radial direction runs from the outside toward an unspecified center. Keep a prefix if it can be followed by arbitrarily many more edges. This defines **extendible**. One finite integer need not follow such a path indefinitely.

Up to time rotation only five eight-step schedules pass the first pair. Only `01010101` admits infinite paths, where 1 means a new high digit. The other four stop within 12 pairs. For the alternating schedule, without quotients, there are 22,601 vertices including the root. Repeatedly discard sinks. This removes 20,739 vertices in 21 rounds. Of the 1,862 vertices left, one is the root. The three cyclic strongly connected components have sizes 1,056, 20 and 20.

There are two initial phases. At depth $d=200$, counting distinct extendible label words gives the following numbers. The last column allows any splitting of each sum, with a positive leading digit. It counts fixed outside strings, before choosing any additional middle.

| First step | Digit pairs | Sums | Inputs, rounded |
|---|---:|---:|---:|
| O, same width | 151,136 | 150,505 | $1.3694\times10^{171}$ |
| H, one more digit | 151,136 | 150,602 | $4.1410\times10^{147}$ |

Group all paths spelling a given prefix by their set of current vertices. Appending a label updates this set deterministically. This avoids double counting even if a prefix has several lifts. The two phases have different first sums, 8 and 17.

## 2. A proof that uses only the first sums

Take $d$ disjoint pairs and allow an arbitrary middle, including the empty word. The two bounds below use $r=d\bmod5$ and zero-based indexing.

```math
\begin{aligned}
E(d)&=6\lfloor d/5\rfloor+(14,14,15,16,18)_r &&(d\ge43),\\
F(d)&=6\lfloor d/5\rfloor+(12,13,15,16,16)_r &&(d\ge54).
\end{aligned}
```

- If the input agrees with the sums of an extendible prefix, then no palindrome occurs through $E(d)$.
- If its first $d$ sums actually recur at step eight, then no palindrome occurs through $8+F(d)$. The path available here might end after exactly $d$ pairs. It protects the input through $F(d)$ and, since the sums repeat, provides the same guarantee starting at step eight.

Work backwards from the outermost pair requested at any positive time. To force the first $j$ output pairs one needs the first $j$ input sums for the low digits. For the high digits start looking for a carry reset at index $j+1-g$ (one-based), where $g$ is the width increment. A sum below 9 forces carry zero, one above 9 forces carry one. A 9 passes on the unknown carry. Read through the first reset. This also forces the advertised width at that step.

Once a reset is found, the number of pairs read becomes the new requirement one phase earlier. That phase can use the same pair if it adds a digit. At most two transitions are consumed per pair. Starting with the last requested phase, repeat until time zero. The path can be read periodically in time for this argument, since the predicted digits close after eight phases. Induction forward now proves those digits for the actual integer. At the first pair the only continuing digit pattern alternates $(1,7)$ and $(9,8)$. For the input itself, the graph also forces an odd sum within the first 8 pairs in the extendible case, or the first 12 with finite paths.

For verification form the product of the exterior graph and the backward scan, allowing every starting time phase. It has 3,876 vertices after pruning, 46,132 before. Each edge costs the number $k$ of transitions it resolves. At depth 43 or 54 compute the minimum cost to each reachable vertex. For the appropriate function $f=E$ or $F$, store at vertex $u$ and residue $r$ an upper bound $B(u,r)$ on $f(d)$ minus cost. Check the initial bounds and, on every reachable edge,

```math
B(u,r)+f(d+1)-f(d)-k\ \le\ B(v,(r+1)\bmod5)\ \le\ 0.
```

The increment depends only on the residue. This is a finite induction for every depth. In the extendible case the sets of states that continue to attain equality repeat after 10 layers from depth 43. This proves sharpness for this particular carry test. It does not prove that a palindrome occurs on the following step.

Requesting the first $j$ pairs instead of just the first pair gives another use. For steps 8, 16, 24, 32 and 40 respectively, **8, 15, 20, 28 and 34** extra extendible pairs suffice to fix $j$ pairs. In particular an input spelling the first $j+34$ predicted pairs has the same first and last $j$ digits at all five times, regardless of the center.

## 3. Exponential growth with the number of pairs

In either phase, both the number of distinct digit words and the number of distinct sum words have order $\Theta(\lambda^d)$. The counts of initial splittings have order $\Theta(\beta_i^d)$, with $i=0$ for O and $i=1$ for H.

```math
\begin{aligned}
1.05343350&<\lambda<1.05343351,\\
7.08664254&<\beta_0<7.08664255,\\
5.44142034&<\beta_1<5.44142035.
\end{aligned}
```

Counting paths instead of distinct sum words changes these orders by at most a constant factor. For a fixed sum prefix, choose the unknown carry coming from just inside the last pair in each of eight phases. The sums determine the next phase's outer digits by ordinary addition with that carry, and hence its sums. The phase-zero digits are recovered from the last phase. All cuts then follow. There are at most $2^8$ choices. For splitting weights multiply by $\min(q+1,19-q)$, adjusting the leading pair for a nonzero first digit.

In the main component there are 48 vertices with two internal choices. Compress the paths between them. Time rotations preserving the schedule and simultaneous complementation reduce the unweighted problem to six vertices. Eliminating four more by following paths until the next visit to `agahatdd` or `agbeakdc` gives the matrix below. Its entries record path lengths as powers of $z$. The smallest positive zero of $\det(I-M(z))$ is $1/\lambda$.

```math
M(z)=\begin{pmatrix}
z^{23}+z^{24} & z^{25}+z^{27}+z^{39}\\
z^{22} & z^{16}+z^{53}
\end{pmatrix}.
```

With weights, keep the time phase and use only simultaneous complementation, leaving 24 vertices. The compressed equations are equivalent to the eigenvector equations on the original component by substitution along deterministic segments. At both endpoints of every displayed interval the verifier checks a strict componentwise inequality with a positive vector using integers. At the lower endpoint, put $z$ equal to its reciprocal and the matrix times the vector exceeds the vector. At the upper endpoint the inequality reverses. The other two cycles have strictly smaller rates by multiplying their edge weights. Perron–Frobenius on the main component and summation over the smaller ones give the stated orders.

[Verifier](../scripts/decimal_streams.py) · [Counts, vectors, finite certificates and examples](../results/decimal_streams.json)

```sh
python3 scripts/decimal_streams.py
```
