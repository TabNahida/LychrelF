# The last possible pair before binary repetition is forced

**English** · [简体中文](binary-finite.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Consider a single binary reverse-and-add step. Use the input's reflected positions to read the two sides of the output inward, skipping a possible new leading carry. Fix the low side to alternate as `01`. Write down a block of $v$ high digits and ask for repetitions of that block opposite the low side.

Some blocks [work at every depth](binary-loops.md). Discard those. The following table gives the maximum remaining length $M(v)$ in **pairs**. Reaching one pair beyond the stated value proves that the **same two blocks in the same phases** can occur at arbitrary depth. Each depth may use a different integer.

| Length $v$ | $M(v)$ | High words attaining it with low `01` |
| --- | ---: | ---: |
| 1, 2, 3 | 4 | 1 |
| Even, $v\ge4$, residue 0 or 4 modulo 6 | $3v-2$ | 1 |
| Even, $v\ge8$, residue 2 modulo 6 | $3v-4$ | 1 |
| $9,15,21,\ldots$ | $3v-6$ | 2 |
| $v\ge5$, residue 1 or 5 modulo 6 | $4v$ | $2^{\lfloor (v+1)/6\rfloor-1}$ |

Complement both sides to obtain the other low phase. For $v=9$, the high words `010010100` and `010011010` reach 21 pairs. No other finite word gets that far. A 22nd pair already certifies arbitrary depth. Among all high words of length nine, 60 work indefinitely, and 54 of those have least period nine.

## All extremal words

For lengths at most three, use all ones. For lengths 2 and 3 this is a repeated constant. Both words of **least** period 2 and all six of **least** period 3 repeat indefinitely.

At larger lengths, the table below describes the first three nontrivial cases. The prefix is truncated to make the full word exactly $v$ digits long. For the remaining odd lengths see the [six-digit block description](binary-patterns.md).

| Residue modulo 6 | Alternating prefix | Suffix | Example |
| --- | --- | --- | --- |
| 0 or 4 | `1010…` | `01` | `101001` |
| 2 | `1010…` | `0101` | `10100101` |
| 3 | `0101…` | `010100` or `011010` | `010010100` |

There is no hidden shorter period in these examples. In general, if a finite word survives more than $2v$ pairs, its least high period must be $v$. Otherwise the period $d$ is at most half of $v$. Already $4d+1$ pairs force an indefinite walk, by the two-phase closing argument for odd $d$ and the three-lap criterion for even $d$.

## How the third lap forces the prefix

Encode the low and high carries by $p=2c+d$. On the output digits $x,y$ there is at most one successor $q$. The local addition equations imply

```math
p+q\equiv y-x\pmod 3.
```

For even $v$, consider the three states at positions $0,v,2v$. If two coincide, a closed part can repeat forever. Otherwise three distinct states have read the entire third-lap prefix. Among any two consecutive high digits read by all three, the second must be the complement of the first. This follows by checking the four states in the [local table](../formal/BitThree.lean).

For odd $v$ divisible by 3, denote the three states by $a,b,c$. Follow two walks together, keeping the one reading a low zero first. The difference between the second and first state increases by one modulo 3 per step. After one lap, $(a,b)$ becomes $(c,b)$. Therefore $a$ and $c$ agree modulo 3. If they differ they must be 0 and 3, and the only way both can read the same output pair is $x=y$. The third-lap prefix is therefore forced to start with zero and alternate.

A nonempty alternating prefix acts on the states in exactly the same way when six more alternating digits are appended. [BitTrim](../formal/BitTrim.lean) proves the reduction. [BitEnds](../formal/BitEnds.lean) checks the remaining two, four or six high digits. Every surviving finite suffix breaks the required alternation at its first digit, which excludes the next pair.

## Verification

[BitComplete](../formal/BitComplete.lean) proves the bound and [BitTies](../formal/BitTies.lean) counts the words. The [native enumeration](../results/binary_loops.json) checks every block through length 24. [Direct arithmetic](../results/binary_finite.json) checks 124 ordinary sums, including examples for lengths up to 604.

```sh
xmake -b binary_loops
python3 scripts/binary_loops.py --search
python3 scripts/binary_finite.py --lean
```

```python
from scripts.binary_finite import integer, peak, select

assert peak(9) == 21
x, y, carry = select(9, 0)
word, output = integer(9, 0)
assert len(word) == len(output) == 50
assert output[3:12] == y
```
