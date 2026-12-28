# What the last four decimal returns force

**English** · [简体中文](decimal-terminal.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Suppose the same decimal ends return every eleven additions. Four returns require at least 25 digits between those ends at the start. Could 29 digits pay for a fifth? **No.** The bound from the last four returns is strict as soon as even one earlier return is required.

## 1. The bounds

Use ordinary reverse-and-add, continuing through palindromes. At steps $p,2p,\ldots,Rp$ compare the first and last $d$ digits with the input, of width $2d+r$. Keep $d$ fixed. Comparing only the $d$ sums of opposite digits also suffices for the following conclusions.

| Spacing and scope | Rounds | Necessary initial gap |
|---|---|---|
| 11, $d\ge58$ | $R\ge4$ | $r\ge4R+9$ |
| 11, $d\ge58$ | $R\ge5$ | $r\ge4R+10$ |
| 12, neutral, $d\ge71$ | $R\ge4$ | $r\ge R+15$ |

The first and last constants are attained by [the four-round examples](decimal-neutral.md) at every allowed depth. The second row excludes equality in the first row beyond four rounds. It does not claim the minimum at five. The last row concerns the neutral exterior only. The [nine-pair type](decimal-fixed.md) behaves differently.

For eleven steps also count deviations $D$ as in [the core calculation](decimal-lifetime.md). Strip all outer pairs summing to nine from the middle at every step. Whenever the phase is zero, a deviation means that the first eight remaining sums are missing or differ from $(14,14,9,9,4,12,14,13)$. Then

```math
R\ge4\quad\Longrightarrow\quad 4R+D+5\le r .
```

This too is sharp. Of the 183 minimum profiles at four rounds, 154 have four deviations and 29 have three. For example, if $r\le4R+58$, at most 53 phase-zero steps can deviate.

## 2. Stop before the last four rounds

Use the [neutral phase and normalized sums](decimal-lifetime.md). The carry bit tells whether to complement all digits to nine. In a core with a successful next step, the first normalized sum is above nine. Take $M=25$ at spacing eleven or $M=19$ at spacing twelve. At every step before the last four rounds at least four whole rounds remain. The core at each such step has width at least $M$. Its own phase is allowed in the four-round search, and restoring an outer pair of sum nine would preserve its evolution.

For each starting phase $s$, let $W_s(u)$ be an upper bound on the accumulated charge minus $p$ times the decrease in core width at a prefix $u$. An ordinary step costs $f=4$ at spacing eleven or $f=1$ at twelve. In a second calculation at eleven, add 11 to $f$ for a deviation, charging it even when the visible prefix is too short to decide. Require $W_s\ge0$ initially. For every possible transition $u\to v$ with a certified lower bound $\ell$ on width loss, require

```math
W_s(v)\ge W_s(u)+f-p\ell .
```

Try both possible inner carries, as in the outgoing calculation. If only a prefix of the destination is known, take the minimum incoming bound over all its extensions. The partitions read at most eleven pairs at spacing eleven and nine pairs at twelve. The preceding width bound ensures there are enough pairs.

Stop after $p(R-4)$ steps. The phase is again $s$. Let $m$ be the current core width and $F$ the charge so far. Summing the inequalities gives the first inequality below. The second is the finite test in the next section.

```math
F-p(r-m)\le W_s(u)\le p(m-M).
```

Cancel $m$. The basic costs give the first and last rows. The weighted calculation counts all deviations except those in the last four rounds, which contribute at most four.

## 3. A finite test at the stopping point

At $m=M$ all the minimum profiles have $W_s=0$. Write $W_s=pg$ at the original phase. At $m\ge M+g$ the desired bound follows immediately. For $M<m<M+g$, the outgoing score $V$ first discards any prefix that cannot pay the basic cost $4pf$ of four more rounds. A candidate must satisfy

```math
4pf-pm\le V(u,\min(m,26)).
```

| Spacing | Prefix leaves | Distinct transitions | Cases before outgoing test | Cases after test |
|---:|---:|---:|---:|---:|
| 11 | 125,613 | 196,624 | 109,695 | 10,604 |
| 12 | 155,412 | 257,638 | 95,383 | 61,695 |

A case fixes a phase, a prefix and a width. The weighted test adds 14,230 cases. Both [forward](../scripts/decimal_neutral.cpp) and [backward](../scripts/audit_decimal_neutral.cpp) column searches exclude every completion. The [report](../results/decimal_terminal.json) lists the counts by width.

For strictness at eleven, require a last incoming edge. At all 183 minimum profiles its best possible incoming value is negative or the edge is absent. At $m=M+g>M$, reaching equality through a last edge and passing the outgoing test leaves 5,380 cases. All are among the weighted exclusions. Thus the basic inequality is strict when $R>4$.

## 4. Reproduction and scope

```sh
xmake -b decimal_lifetime
xmake -b decimal_neutral
xmake -b audit_decimal_neutral
python3 -I -B scripts/decimal_terminal.py --keep build/terminal
python3 -I -B scripts/decimal_terminal.py --read build/terminal --lean
python3 -B -m unittest tests.test_decimal_terminal
```

[Python](../scripts/decimal_terminal.py) checks the [C++ scores](../scripts/decimal_lifetime.cpp) by integer block arithmetic and verifies the coverage of the final searches. [Lean](../formal/DecimalTerminal.lean) proves the terminal implication, accumulation along a walk and the arithmetic for the four bounds. [Two checkers](../results/decimal_terminal_lean.json) replay 1,969 declarations. The transition tables, the candidate lists and the finite exclusions are checked outside Lean.
