# Copying the full orbit of 196 through ten million steps

**English** · [简体中文](decimal-copy.zh-CN.md) · [Topic index](topics.md)

Place the decimal string `196` at each end of an arbitrary digit string $V$, adding $k$ zeros on each side of $V$. Allow the empty string and keep all zeros.

```math
n=196\ 0^k\ V\ 0^k\ 196.
```

Here juxtaposition joins digit strings. With **5,376,822 zeros on each side**, for every step from zero through ten million, both ends of $T^j(n)$ read **the entire decimal expansion** of $T^j(196)$. The width of each copy changes with the reference. At the last step it is 4,139,969 digits.

If only a palindrome obstruction is needed, [a shorter construction](decimal-guard.md) controls the growth and the first mismatch. Here the requirement extends all the way to the last digit of both copies. The [general theorem](copy-budget.md) gives 6,000,001 zeros for the same horizon without using the growth history.

## A bound for every later horizon

Let $t$ be the requested number of additions. Each row gives a sufficient padding $D$ per side through step $s$. For any $t\ge s$, $\lfloor(3t+C)/5\rfloor$ zeros per side suffice for all steps through $t$. At a listed endpoint use the smaller bound $D$.

| $s$ | Pairs retained | $D$ | $C$ |
|---:|---:|---:|---:|
| 1,000,000 | 3 | 547,046 | −264,761 |
| 1,000,000 | 4 | 541,067 | −294,655 |
| 1,000,000 | 5 | 537,895 | −310,516 |
| 10,000,000 | 3 | 5,468,415 | −2,657,917 |
| 10,000,000 | 4 | 5,408,532 | −2,957,333 |
| 10,000,000 | 5 | 5,376,822 | −3,115,883 |

For example, 5,388,558 zeros on each side copy the full orbit through step 10,019,558, the [extended finite horizon](decimal-guard.md). These are sufficient bounds. They do not establish minimality or decide whether 196 ever reaches a palindrome.

## From a growth sequence to a sufficient length

Use the [recorded growth bits](decimal-orbit.md) of 196. The reference either gains one digit ($e=1$) or keeps its width ($e=0$). In the step calculation of the general theorem, $h$ denotes the carry out of the middle towards the high copy. At most $d=\max(e,h)$ zeros are charged on each side.

Keep $K$ opposite sums immediately inside the remaining padding. Start with every element of $\lbrace 0,\ldots,18\rbrace^K$. Add the sums as decimal columns from both sides, starting the low carry at zero and allowing either high carry from beyond these pairs. When $d=1$, prepend $h$ to the high digits. When $d>e$, prepend zero to the low digits. Sum the corresponding digits and keep the first $K$ entries.

For a path through step $s$ write $A$ for its total charge. At the endpoint evaluate the [price table](copy-budget.md) using the two outer sums of the reference and the three outer sums of the middle. Call this value $P_s$. Take both maxima over every allowed path.

```math
D=\max A,\qquad C=\max(5A+P_s-3s).
```

All charges are nonnegative, so $D$ also covers every earlier step. For $t\ge s$ sum the universal inequality $5d+P_{j+1}\le3+P_j$ from the endpoint. The total charge through $t$ is at most $\lfloor(3t+C)/5\rfloor$. The same estimate applies up to a proposed first overspend, because any prefix of the finite state calculation admits a continuation with either next incoming bit. Thus there is always enough padding to justify the next step.

## Independent computations

The [CPU solver](../scripts/decimal_copy.cpp) works backwards. It retains all states reachable from any initial state over the last seven growth bits, or the entire history when shorter. Each retained state has both successors checked against the next set. The terminal prices in a fixed row differ by at most five. Maximizing $6A+P_s$ therefore finds a path maximizing both $A$ and $5A+P_s$.

The [CUDA solver](../scripts/cuda_copy.cu) visits every state at every step and keeps the two maxima separately. For five pairs this is $19^5=2476099$ states per step. [Python](../scripts/decimal_copy.py) checks small schedules forwards, reconstructs the price table and verifies the input transcripts. The two long computations agreed on all six [results](../results/decimal_copy.json).

Use the directory saved with the [orbit commands](decimal-orbit.md). Omit the CUDA target and the flag to run on the CPU alone.

```sh
xmake -b decimal_copy
xmake -b cuda_copy
python3 -m unittest tests.test_decimal_copy
python3 -B -I scripts/decimal_copy.py --long build/orbit-check --cuda
```
