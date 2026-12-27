# Palindrome avoidance for every two-step decimal shift

**English** · [简体中文](tenfold-steps.zh-CN.md) · [Topic index](topics.md)

The [two-step classification](decimal-tenfold.md) covers decimal words of unbounded width. In the table, a packet means `1135045`, a run of nines of any length, then `8864954`. The run lengths obey the symmetry rule of the classification.

Every input in the indicated family avoids palindromes from the start **through the stated step inclusive**. These are lower bounds on waiting times. They do not establish that any decimal number is Lychrel.

| Packets | Step | Individual inputs checked | Subtrees covered | Deepest pair count |
|---|---:|---:|---:|---:|
| Any | 100 | 26,080,336 | 13,040,169 | 113 |
| At most two | 1,000 | 420,050 | 641 | 693 |
| One | 10,000 | 12,652 | 1 | 6,333 |

## Why finitely many checks cover all lengths

Read the [outside pairs](tenfold-rank.md) inward. Start with the seven pairs of `1135045` and `4594688`. After every complete fixed block or repeat, there are two ways to stop, giving an even word or a word with the current repeat digit in the center. Check both by ordinary addition. To continue, either append the next repeat pair or switch to the other fixed block of seven pairs. The number of fixed blocks read on this side equals the number of packets in the finished word.

At any node, consider **every** possible filling between its two known ends. Let $A,B$ be the two known strings read inward, each of length $d$. On adding the reversal, the low $d$ digits are determined. The high part is the decimal sum of $A$ and $B$ with a possible incoming carry 0 or 1. If both lengths agree, keep their common prefix and at most $d$ matching low positions. Never treat an undetermined position as fixed.

Repeat on the shorter known ends. If at each time up to the horizon at least one known pair is unequal, that single argument covers the entire subtree, including both possible centers. Otherwise check both centers explicitly and continue the allowed branches. Both programs fail if a branch reaches the resource limit unresolved. With unrestricted packets, every unpruned node has two children and contributes two finite inputs, which explains the first row's subtree count.

For one packet this has a simple interpretation. The first seven pairs plus 6,326 repeated pairs already force a mismatch at each of the 10,001 times. This covers every run of at least 12,652 nines. Shorter runs give the 12,652 individual inputs.

## Independent computations

[The streaming implementation](../scripts/tenfold_steps.cpp) settles the inward carry on a run of pair sums equal to nine when the next different sum arrives. Closed words use groups of eight bytes per addition. [The independent audit](../scripts/audit_tenfold_steps.cpp) recomputes each high end under both incoming carries and adds closed words one digit at a time. The two runs agree on all counts, depths and sums of initial and final widths in the [results](../results/tenfold.json). Python also checks four shorter runs with integer arithmetic.

The first Python command checks the stored tables and the second repeats both native searches. The final command runs the Lean proofs for the classification, counts and half recovery. The finite avoidance bounds use the two separate C++ checks.

```sh
xmake -b tenfold_steps
xmake -b audit_tenfold_steps
python3 scripts/tenfold.py
python3 scripts/tenfold.py --search --workers 4
python3 scripts/tenfold.py --lean
```
