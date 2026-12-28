# Six decimal pairs can exclude the first 38 additions

**English** · [简体中文](decimal-six.zh-CN.md) · [Topic index](topics.md)

Start with `790091000483991799`. Its first six opposite sums, read from the outside in, are $16,18,7,1,18,10$. Keep just those sums and replace the middle by **any finite string of decimal digits**. No such input can reach a palindrome in the first 38 additions. On step **39** the displayed start reaches `1347523267597348734378437957623257431`.

## 1. Exactly four words need 39 additions

For each six-sum word $q$, minimize the first **positive** palindrome time over all integers of at least 12 digits with those sums. Write $h(q)$ for that minimum. Initial palindromes are allowed. This extends the [five-pair result](decimal-quints.md). The maximum of these minima bounds how much the six sums alone can tell us. An individual completion might wait much longer.

Among $18\cdot19^5=44{,}569{,}782$ choices, exactly 520 have minimum 36, 76 have minimum 37, 52 have minimum 38 and four have minimum 39. All four 18-digit starts below reach the same palindrome above. The encoding uses `A` through `I` for 10 through 18.

| Word | Witness in Lean | 18-digit starts hitting at 39 |
|---|---:|---:|
| `GI71IA` | `790091000483991799` | 2,217,456 |
| `GI7AIA` | `790191000483999799` | 9,978,552 |
| `GIG1IA` | `797091000483991999` | 831,546 |
| `GIGAIA` | `797191000483999999` | 3,741,957 |

Each word has **27** ways to add three inner sums and hit on step 39. No shorter input works. We checked every length from 12 to 18, trying all further sums and any center digit. For a sum $a$ there are $\min(a+1,19-a)$ ordered splits into digits, with one split removed for a forbidden leading zero if necessary. Multiplying the counts for each word and summing gives **16,769,511** starts.

## 2. Why a match at both ends can be too early

Let $d(q)$ be the prediction when the high carry entering the six pairs may be chosen freely at each step. It agrees with the true minimum for 42,062,847 words. For **2,506,935** words it is early. The largest difference is **31** for 20 words. For instance `F59248` gives $d=4$ and $h=35$, with witness `600000088842959`.

The [C++ checker](../scripts/decimal_prefix_audit.hpp) recomputes the two successors from the two place-value sums. Every free distance must equal 1 on an immediate match and otherwise one plus the smaller successor distance. Positive labels satisfying these equations give an exact distance. To exclude earlier hits it uses [both one-step carry rules](decimal-delay.md) and splits the initial word into all 19 possible next sums, up to depth 14. Reading both directions of the full word and then padding with zeros also covers short and overlapping middles.

This leaves **313** word–time combinations for 113 words. [Python](../scripts/decimal_six.py) enumerates the 2,323 distinct histories of the carries and any digit shifted across the boundary. Each edge removes another pair at every time in a history, retaining equality at the proposed hit. The full graph has 524,200 vertices and 1,337,289 labelled edges. Every finite completion must eventually reach an empty or one-digit center. None of these vertices accepts one. Cycles do not change that conclusion.

## 3. Reproduction and scope

The [compressed table](../results/decimal_six.txt.xz) stores `d h middle` in ascending base-19 order from `100000` through `IIIIII`. Its zero-based row number is the base-19 value minus $19^5$. The final character is `_` for an empty center or the central digit. The preceding characters give further sums. The table has one witness per row, of length 12 to 558. [All counts, shortest examples and remaining intervals](../results/decimal_six.json) are available separately.

The default audit checks the lower bounds and [adds literal digits](../scripts/audit_decimal_six.cpp) for every upper witness. The optional integer replay chooses the other extreme for the digit splits. [Lean](../formal/DecimalThirtyNine.lean) proves the four exact step-39 statements. [Two checkers](../results/decimal_six_lean.json) replayed 9,461 declarations. The full census and minimum-width counts are computational.

```sh
xmake -b audit_decimal_six
python3 -I -B scripts/decimal_six.py --lookup GI71IA
python3 -I -B scripts/decimal_six.py
python3 -I -B scripts/decimal_six.py --literal
python3 -I -B scripts/decimal_six.py --lean
```

To repeat the full search with a CUDA build, use the commands below. The [GPU pass](../scripts/cuda_six.cu) looks for short completions. The [CPU pass](../scripts/decimal_delay.cpp) searches the remaining cases. Alternative witnesses are allowed only if all times agree and the new integers pass a literal replay. No GPU is needed to verify the stored table.

```sh
xmake -b decimal_delay
xmake -b cuda_six
python3 -I -B scripts/decimal_six.py --search
```
