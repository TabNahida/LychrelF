# Four questions decide all binary inputs below 65,536

**English** · [简体中文](binary-frontier.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Among the positive integers below 65,536, a positive step is palindromic for **39,256**, and **26,042** provably avoid palindromes at every positive step. Each of the other **237** has exactly the same answer as one of four inputs. This is a conditional classification. It neither settles those four answers nor asserts that they are independent.

## What remains to be decided?

All numbers in the tables are written in decimal. Use binary reversal in $T$. Let $A,B,C,D$ be the indicators that the four representatives in the table are strict Lychrel numbers, in that order. They are all initially nonpalindromic. In each row every member reaches the indicated integer in at most nine additions, without encountering a positive-time palindrome on the way.

| Representative $a$ | $T^9(a)$ | Group size | Initially nonpalindromic |
|---:|---:|---:|---:|
| 4,262 | 501,207 | 86 | 85 |
| 17,498 | 1,645,155 | 46 | 46 |
| 33,378 | 4,384,011 | 49 | 48 |
| 33,898 | 4,579,443 | 56 | 56 |

The exact counts, first testing [only positive steps](positive-steps.md) and then also testing the initial input, are

```math
\begin{aligned}
N_+ &=26042+86A+46B+49C+56D,\\
N_0 &=25885+85A+46B+48C+56D.
\end{aligned}
```

The two palindromic inputs in these groups are 7,511 and 52,659. They fail the strict test at step zero. The [count table](../results/binary_frontier.json) also gives results for smaller intervals. Through **4,261** all answers are determined, with 1,510 positive-step and 1,484 strict Lychrel numbers. Through **17,497** the counts are $6426+32A$ and $6361+31A$.

## How the evidence works

For each input $n$ start testing at $T(n)$. The three possible certificates are a palindrome, a meeting with a table entry in the second column, or the [four-step equality](binary-rate.md) for an iterate $x$ of bit length $d\ge4$.

```math
T^4(x)=2x+3\cdot 2^{d-1}.
```

The equality rules out every future palindrome, including $x$ itself. The [Lean proof](../formal/FrontierLogic.lean) also checks every earlier positive step. At a meeting, both trajectories have exactly the same future. The proof uses [binary reversal by bytes](../formal/FrontierBits.lean) proved equal to the ordinary operation and [counts each input](../formal/FrontierCount.lean) under both conventions.

The [certificate file](../results/binary_frontier.txt) contains 32 four-digit hexadecimal entries per line except the last, in order starting at 1. An entry is $16(t-1)+8u+v$. Here $t$ is the positive stopping time, $u$ is one for a nonpalindromic input, and $v$ is zero for a palindrome, one for the equality, or 2 through 5 for the four meetings in order.

[C++](../scripts/binary_frontier.cpp) follows each input separately. [Python](../scripts/binary_frontier.py) shares suffixes and regenerates every entry. The latest first palindrome in this search occurs at step 89, with smallest example 19,962. The latest first positive-time equality among the certified members occurs at step 566, with smallest example 33,896. The scans determine these delays. The [kernel replay](../results/binary_frontier_lean.json) covers validity and counts without depending on minimality of the recorded time.

```sh
xmake -b binary_frontier
python3 scripts/binary_frontier.py --search --lean
```

## A finite separation test

In the first **4,194,304 additions** from each representative there is no palindrome and no four-step certificate. In fact the trajectories do not even meet each other within that horizon, allowing different numbers of additions for the two inputs.

| Seed | Bits after 4,194,304 | Next extra carry from time | First time at 2,387,000 bits | Last 32 bits there (hex) |
|---:|---:|---:|---:|---:|
| 4,262 | 2,386,501 | 4,194,316 | 4,195,168 | `200005fa` |
| 17,498 | 2,384,384 | 4,194,304 | 4,198,910 | `0b0be1fe` |
| 33,378 | 2,384,167 | 4,194,306 | 4,199,146 | `10000036` |
| 33,898 | 2,384,090 | 4,194,336 | 4,199,372 | `5e1d2fd0` |

Every start is even. Each addition changes parity, and every odd term grows by a bit. An extra carry means growth from an even term. After a successful four-step test all such extra carries would cease. Each row exhibits a later one. For separation, a common term below 2,387,000 bits would have a unique future first reaching that width. The four distinct endings rule it out. Neither argument decides infinite avoidance.

The [finite checkpoints](../results/binary_stretches.json) include the digest of the whole hexadecimal integer at powers of two. The [full comparison](../scripts/binary_stretches.py) compares the integers themselves, using GMP in C++ and byte reversal with Python integers. This computation is separate from the kernel proof.

```sh
python3 scripts/binary_stretches.py --full
```
