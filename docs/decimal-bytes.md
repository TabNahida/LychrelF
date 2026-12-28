# Two ways to propagate decimal carries four columns at a time

**English** · [简体中文](decimal-bytes.zh-CN.md) · [Topic index](topics.md)

The [196 computation](decimal-orbit.md) records the first unequal pair at each step, including step zero. Two GPU implementations produce the same transcript from different states. One keeps the integer, the other keeps just its length and half the opposite sums. A checkpoint is a plain decimal integer that either program can read.

## 1. What passes through a group of four?

Read in the direction of addition. Let $q_i$ be a sum of opposite digits, $0\le q_i\le18$. For a carry $e\in\lbrace 0,1\rbrace$ into the first column, pack one sum per byte. In hexadecimal the threshold is `0x09090909`.

```math
W=q_0+256q_1+256^2q_2+256^3q_3,\qquad N=9(1+256+256^2+256^3).
```

The outgoing carry is one exactly when $W+e>N$. Start from the last column. A sum above nine generates a carry, a sum below nine absorbs it and a nine passes it on. The most significant byte different from nine therefore decides the comparison. Only $W=N$ requires looking further back. For example, the sums $18,9,9,7$ with an incoming one emit $9,0,0,8$ in that order and leave no carry.

## 2. Storing the sums

[cuda_pairs](../scripts/cuda_pairs.cu) adds `0xf6f6f6f6` and the incoming carry to the word. Each byte receives $246=256-10$. The machine carries into the next byte precisely when the decimal total reaches ten. An overflowing column leaves the correct digit. The other columns leave a byte between 246 and 255. Its top bit indicates that ten must be added to its low nibble, modulo sixteen. This correction stays within the byte.

The sequence of sums is symmetric. For an integer of $n$ digits the program stores only $\lceil n/2\rceil$ sums, reflecting them at the centre when needed. One thread updates sixteen pairs in four groups. It runs the same arithmetic in both directions. On growth, the high digits move one place and the outgoing carry supplies the leading one. The last full integer is recovered from the **preceding** sums and checked against the final sums.

## 3. Keeping every digit

[cuda_orbit](../scripts/cuda_orbit.cu) reads the opposite digits from the full array. It adds $118=128-10$ to each column, so the high bit detects a decimal carry without any byte overflow. Shift these bits one place left in the machine word to feed the next bytes. The first test settles column one, and three updates settle columns two through four. Add the incoming bits to the original sums and subtract ten times the outgoing bits. The outer boundary groups are evaluated digit by digit.

## 4. What was verified?

[Lean](../formal/DecimalBytes.lean) proves both four-column formulas, the outgoing comparison and the exceptional role of the all-nine word. The [kernel report](../results/decimal_bytes_lean.json) records independent replay and a damaged proof rejected by both checkers. [Python](../scripts/decimal_bytes.py) also tries all $2\cdot19^4=260642$ inputs against decimal division. These checks cover the arithmetic inside a word. The GPU tests separately check grouping, reflection, odd and even lengths, chains of nines, restart points and the entire five-line transcript.

```sh
python3 -I -B scripts/decimal_bytes.py --lean
xmake -b decimal_orbit
xmake -b cuda_orbit
xmake -b cuda_pairs
LYCHRELF_CUDA=1 python3 -B -m unittest tests.test_decimal_orbit tests.test_cuda_pairs
```

For an additional check, `cuda_pairs` accepts `--warp` to use bit masks across lanes. `cuda_orbit` accepts a final `--scalar` to scan backwards separately for each digit. To resume, save the integer following `last` and pass `-` as the seed. A fresh transcript starts at local step zero, so a join counts the shared term once.

```sh
build/native/cuda_pairs 196 10000 > first.txt
sed -n 's/^last //p' first.txt > point.dec
build/native/cuda_pairs - 10000 < point.dec > second.txt
build/native/cuda_orbit - 10000 < point.dec > check.txt
cmp second.txt check.txt
```
