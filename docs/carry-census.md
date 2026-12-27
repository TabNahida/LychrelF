# An all-base census of short shifts

**English** · [简体中文](carry-census.zh-CN.md) · [Topic index](topics.md)

Fix $2\le p\le14$ and $2\le D\le2+\lfloor56/p\rfloor$. Across **all integer bases** there are 72,108 triples $(p,b,x)$ with $x$ a positive $D$-digit input and $T_b^p(x)=bx$. Of these, 68,585 have palindromic inputs. The other **3,523** span **296 bases**, including **225 inputs** with a palindrome strictly inside the shift.

The [list](../results/carry_records.txt) gives one nonpalindromic solution per line, with delay, base and digits from left to right, all in decimal. The omitted inputs are exactly the [palindromes on digits 0 and 1](pal-shift.md) in base $2^p$. Width one adds just $x=1$ in that base for each delay. The [report](../results/carry_records.json) records work counts and the digest including the palindromes.

| Delay | Last width | Nonpalindromic starts | With an interior palindrome | Largest base among nonpalindromic starts |
|---:|---:|---:|---:|---:|
| 2 | 30 | 2690 | 0 | 142414 |
| 3 | 20 | 404 | 82 | 4724504 |
| 4 | 16 | 200 | 42 | 21014056 |
| 5 | 13 | 90 | 33 | 4157504 |
| 6 | 11 | 62 | 31 | 133922944 |
| 7 | 10 | 29 | 14 | 4292608256 |
| 8 | 9 | 18 | 8 | 137420079616 |
| 9 | 8 | 10 | 4 | 196991 |
| 10 | 7 | 5 | 2 | 787199 |
| 11 | 7 | 6 | 3 | 3709372 |
| 12 | 6 | 3 | 2 | 4195327 |
| 13 | 6 | 3 | 2 | 16779263 |
| 14 | 6 | 3 | 2 | 67112959 |

## Independent checks

The [inversion theorem](carry-inversion.md) fixes the two exterior columns, leaving at most 56 free bits. Both C++ programs enumerate records. Neither scans a prescribed interval of bases. A palindrome anywhere before the final step is allowed in this census.

At a pair of opposite columns the outgoing bits can differ only at digit sum $b-1$, and then each output equals its own incoming bit. The next sum is still $b-1$, so the next outputs again equal the respective inputs. The [inside-out program](../scripts/audit_carry_records.cpp) imposes just these local conditions, then tests each recovered candidate by undoing single additions.

The [outside-in program](../scripts/carry_records.cpp) uses the additional fact that the differing bits occupy one interval. When the inputs first agree again the sum becomes 0 or $2b-2$. After $j\le p-2$ further steps its distance from that endpoint is at most $2(2^j-1)<b-1$, since $b\ge m=2^{p-1}$. Another divergence is impossible. This leaves 199,456,539,951 records across 136 jobs. Of those 7,837,772 give an integral base at least $m$. Each survivor has its digits reconstructed and its entire carry record checked in the forward direction.

The inside-out search also uses a different formula for the base. With the notation of the [inversion proof](carry-inversion.md), form symmetric weights $\lambda_i$ satisfying $\lambda_i=m(\lambda_{i-1}+\lambda_{i+1})$ in the interior. For $D=2k+2$ start the two middle weights at $m^k$. For $D=2k+1$ set the central weight to $2m^k$ and its neighbors to $m^{k-1}$. Multiplying the full symmetric column equations by the weights cancels the interior sums and gives

```math
b=\frac{\sum_{i=0}^{D-1}\lambda_i w_i}
 {\lambda_0-m\lambda_1+\sum_{i=0}^{D-2}\lambda_{i+1} w_i}.
```

The two sorted outputs must agree word for word. [Python](../scripts/carry_records.py) replays every shift using ordinary integers, obtains the carry into each cut from the sum of the two suffix residues and checks both fractions. The [Lean replay](../results/carry_records_lean.json) covers the general inversion and the [shortest shifts](short-shifts.md). The exhaustive counts rely on the two programs.

The first two commands check the saved data and proofs. The last three rerun both searches, which can take much longer.

```sh
python3 scripts/carry_records.py
python3 scripts/carry_records.py --lean
xmake -b carry_records
xmake -b audit_carry_records
python3 scripts/carry_records.py --search
```
