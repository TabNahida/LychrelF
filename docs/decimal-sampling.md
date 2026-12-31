# How often must we inspect a decimal orbit?
**English** · [简体中文](decimal-sampling.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Three or four sums of opposite digits can rule out a palindrome between observations. For the 26 starting labels marked ◆ below, a gap of **six additions** is safe. Seven is too many. Lean proves these statements directly about ordinary integers, without assuming that the width changes repeat.

With both endpoints marked ◆, [a second theorem](decimal-diamonds.md) allows gaps of twelve. At most one palindrome can occur in the whole interval, even if it contains many such gaps.

## 1. Read a label

Write the positive integer in decimal. Add its first and last digits, then its second and penultimate digits, and so on. If necessary continue across the centre, using zeros beyond the full width. Encode 10 to 18 by `A` to `I`. For example, `100119553` gives $(4,5,5,10)$ and the label `455A`. The first row uses only three sums. Every other row uses four. A term is **listed** if its sums give any label in the table.

| Indices | Growth bits | Cycle of input labels |
|---:|:---|:---|
| ◆ 0–7 | `01` | `8C9 H50 8D5 H6B 8E8 H8H 8GG HDE` |
| 8–19 | `0001` | `15AA 2B11 5233 A466 15AC 2B16 523C A475 15BC 2B36 527C A4F4` |
| 20–26 | `0000111` | `1355 26AB 4D13 9637 IC6E 9C9B A232` |
| 27–35 | `000100011` | `16B7 2D2F 566B ACD3 1477 28EE 4H9A 9F01 A561` |
| ◆ 36–44 | `000100011` | `16A7 2D0F 562B AC52 1487 28GF 4HDB 9F83 A5EB` |
| ◆ 45–53 | `001010101` | `455A 8AB1 H133 8946 GI8D 7GHC FDG5 6ABC D146` |
| 54–64 | `00001110001` | `1377 26EE 4D9A 9701 IE02 9E52 A4A7 1558 2AAH 512F A25B` |
| 65–75 | `00010010111` | `19C7 394G 6I9C DH06 4C86 94HC I9F6 996C IID5 9ID9 A8D3` |
| 76–86 | `00010010111` | `19DB 3974 6IE8 DH9I 4C89 94I9 I9G9 9977 IIEE 9IEA A8E6` |
| 87–98 | `000100100011` | `18B9 2H30 5E70 B8F1 2AE7 519F A39B 14D1 2964 4IC8 9H5I A7DE` |
| 99–110 | `000100100011` | `18EB 2H93 5E98 B89H 2AI7 51HG A3FD 149A 2991 4II2 9HH5 A7GD` |
| 111–124 | `00100101010101` | `3597 6AIE D1IA 45AA 8B11 H233 8A56 H0BD 8826 GG4C 7EB7 F93F 65D9 CB70` |

The 125 labels cover 269 four-sum vectors, with no overlap. Read each cycle left to right and wrap around. The growth bits give the predictions for the corresponding additions, repeating the bit string as necessary. The cycles come from [periodic growth windows](decimal-templates.md), but the theorems here use only membership in this table.

## 2. Four sharp sampling bounds

Start with $x_0>0$, and let $x_{j+1}$ be $x_j$ plus its ordinary decimal reversal. Assume **both** $x_0$ and $x_n$ are listed. No observations are required at intermediate times. The final label can be anywhere in the table.

| Starting label | Gap $n$ | Guaranteed result |
|:---|:---|:---|
| Any of the 125 | 1–2 | Every intermediate label follows the cycle. So do the endpoint and the growth bits. |
| Any ◆ | 1–5 | The same full recovery. |
| Any ◆ | 1–6 | No palindrome among $x_1,\ldots,x_n$. |
| Any ◆ | 1–7 | The endpoint label and all $n$ growth bits follow the cycle. |

Each row fails at the next gap. The first and last labels in the examples are computed from the actual integers.

| Start | Gap | Final integer | What fails |
|---:|---:|---:|:---|
| `12001191` | 3 | `104644650` | `2B11` leads to `15AA`. The prediction was `15AC`. |
| `100299264` | 6 | `10592452959` | `562B` leads to the expected `A5EB`. The first step has unlisted sums `AC53`. |
| `100119553` | 7 | `164755555745` | `455A` leads to `6ABC`. Step four is a palindrome. |
| `130080997` | 8 | `1822421224327` | `8C9` leads to `8A56` in another row. |

The seven-step example shows why predicting the two observed ends in time does not settle the intermediate palindrome question.

```text
100119553 → 456030554 → 911061208 → 1713221327 → 8944444498
          → 17888888996 → 87877777867 → 164755555745
```

## 3. What follows at arbitrary lengths

If both ends of a finite run are listed and no two consecutive terms are unlisted, then all labels follow a single cycle. Each addition determines the low digits of its output from the input sums alone. The next sums fix the high digits by subtraction. Thus from the first output on, the first and last three digits repeat with the indicated cycle, and so do four on the longer labels. This holds even when the ends overlap.

**Infinite criterion.** Suppose $x_0$ has a ◆ label and every six consecutive terms after it include a listed term. Choose that term as the next observation and continue. The seven-step prediction makes each new observation a ◆ label. The six-step exclusion covers every positive time. Hence $x_0$ is Lychrel under the [positive-step convention](positive-steps.md), and $x_1$ is Lychrel even when testing time zero. In particular, a first positive palindrome on such a start requires six consecutive unlisted terms somewhere on the orbit.

The criterion does not supply an integer satisfying the hypothesis forever. Long finite samples such as the [440-step example](../results/decimal_templates.json) do not establish it.

## 4. Proof and replay

At a cut after four sums, the low carry starts at zero at the outer edge. Try both values of the high carry coming from deeper digits. Ordinary column addition then gives the growth bit, the next four sums and whether the four output pairs agree. [Lean proves](../formal/TemplateStep.lean) this covers every real step. On a palindrome the four sums of the output must equal twice the four low digits.

The [two-step check](../formal/TemplateCheck.lean) tests every input label. For the labels marked ◆ [track three facts](../formal/TemplateCases.lean) through a binary tree of depth seven. Record whether all growth bits were predicted, every addition had a disagreeing output pair and every term stayed in the table. Whenever a branch returns to the table, verify the appropriate conclusions for that depth. The proofs use kernel reduction on the actual finite cases. The [six-, seven- and eight-step examples](../formal/TemplateCases.lean) also use integer arithmetic in Lean, as does the [three-step example](../formal/TemplateCheck.lean).

[Finite runs](../formal/TemplateRun.lean) · [Sampling and the infinite implication](../formal/TemplateSampling.lean) · [Replay report](../results/decimal_templates_lean.json) · [Independent Python enumeration](../scripts/decimal_templates.py)

```sh
python3 -I -B scripts/decimal_templates.py
python3 -I -B scripts/decimal_templates.py --lean
```
