# Base four, seed 290, through 4,194,304 additions

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

**Finite audit.** None of the 4,194,305 states from step zero through
step $2^{22}$ is palindromic. The last state contains 1,930,794
base-four digits. The question after that step remains open. Neither
this experiment nor the first 100,000 steps in the original source
ZIP establish infinite avoidance. This extension is outside Lean.

The proof in `formal/FirstMinimum.lean` in the proof ZIP establishes
that the least strict base-four example is either 290 or 318.
With testing from time one the minimum is 255, which is itself
$3333_4$. In the case of 290 the initial word $10202_4$ is asymmetric
and either convention gives the same outstanding question.

## Comparing every step

[quaternary.cpp](quaternary.cpp) stores 32 base-four digits per
64-bit word and reverses two-bit fields without exchanging the bits
within a digit. It shifts out padding at the high end of the original
word and adds with explicit unsigned carries. Each row records the
time, canonical width and zero-based location of the first unequal
reflected pair, or −1 for a palindrome. Step zero, powers of two,
step 100,000 and the final row also contain a complete hexadecimal
integer. No hit stops the native scan.

[verify_290.py](verify_290.py) recompiles the program and compares
every row using Python integers. Python constructs a byte lookup by
repeated division, reverses full bytes and removes padding. It uses
the highest differing bits, while C++ starts at the low end.
Each side obtains the same number of equal end pairs. All 25 full
checkpoints are compared as integers. The digest at 100,000 matches
the original `results/positive_steps.json` field `finite_290`.

The [report](finite_290.json) includes the mismatch histogram,
progressive records, checkpoint digests and the digest of the entire
deterministic native trace. The trace itself is reproducible from source.
Two compiler runs, GCC 13.3 and Clang 18.1 with undefined-behavior
checks, produced identical native traces. Short controls use direct
integer division on 9,967 states over 867 jobs, plus seven invalid inputs.

## The longest matching ends

At step 2,224,820 the word contains 1,024,674 digits. Exactly 35
outer pairs agree, the largest such number in the audit and the
only occurrence of that many matches. Read the two lines inward
from opposite ends. The 36th pair is 1 versus 0.

~~~text
110000000000223323100220220222323211
110000000000223323100220220222323210
~~~

This statistic counts consecutive equal outer pairs, independently of
all later digit comparisons. Both this [record state](state_2224820.bin)
and the [final state](state_4194304.bin) are stored as minimal
big-endian unsigned binary integers. [verify_record.py](verify_record.py)
can re-create the record from 290 in C++ and independently check its
entire value by replaying the last 127,668 steps from the verified
$2^{21}$ checkpoint in Python.

## Reproduction

Use Python 3.10 or later and GCC or Clang with C++20. The full replay
is quadratic in the step limit and can take tens of minutes.

~~~sh
python3 -I verify_record.py
python3 -I verify_record.py --replay
python3 -I verify_290.py --controls-only
python3 -I verify_290.py --native-only --compiler clang++ --ubsan
python3 -I verify_290.py
~~~

The first command checks and displays the stored record directly.
The fourth compares a fresh trace to the saved digest, all checkpoint
digests, the mismatch histogram and the final file. The last performs
the full independent arithmetic comparison.
