# When does the palindrome test start?

**English** · [简体中文](positive-steps.zh-CN.md)

[VanLandingham's definitions](https://p196.org/html/definitions.html)
explicitly allow a Lychrel number to be a palindrome itself. The
first test under this convention is performed **after one addition**.
The original code in this repository also tests the input. Both
questions are useful. All integers in this note are decimal unless
digits or a radix are shown.

| Question | Strict, $t\ge0$ | VanLandingham, $t\ge1$ |
| --- | --- | --- |
| Lean predicate | `Coded.Lychrel hb n` | `VanLandingham.Lychrel b n` |
| Native option | `--from-step 0` (default) | `--from-step 1` |
| Least positive input in base two | 22 | 22 |
| Least positive input in base four | 290 or 318, unresolved | 255 |
| $b^\ell-1$ for $b=2^m$, $m,\ell\ge1$ | Always excluded | Included exactly when $m\ge2$ and $\ell\ge4$ |
| First decimal palindrome for 27972 | 0 | 13 |
| All inputs reaching $A_b$ avoid palindromes forever | Exactly the powers of two | Exactly the even $b$ for which $A_b$ avoids palindromes forever |

The [early account reproduced at p196.org](https://p196.org/html/papers3.html)
already gives the examples 22 in binary and 255 in base four and discusses
a power-of-two extension. We make no discovery claim for these examples.
The exact finite exclusions, the all-length result below and the
distinction between minima are separately checkable.

## Arithmetic bridge

Write $R_b$ for canonical reversal, $`T_b(n)=n+R_b(n)`$ and
$P_b(n)$ for $n=R_b(n)$. A positive integer satisfies $L_j$ when
$`P_b(T_b^t(n))`$ is false for all $t\ge j$. Then
```math
L_0(n)\iff L_1(n)\land\neg P_b(n),\qquad
L_1(n)\iff L_0(T_b(n)).
```
The latter uses $`T_b^{t+1}(n)=T_b^t(T_b(n))`$ and $`T_b(n)>0`$.
See [PositiveSteps.lean](../formal/PositiveSteps.lean) for
`strict_iff`, `next_iff` and `of_strict`. This last implication
transfers all 209 strict catalogue results to $L_1$, including the
72 odd bases. The archive keeps the 209 original proof statements
and a single general implication. It counts each example once.

For the canonical seven-digit target $`A_b=[1,0,b-1,b-2,b-1,0,0]_b`$,
put $`E_b=\{n>0:T_b^t(n)=A_b\text{ for some }t\ge0\}`$. Continue
the orbit after every palindrome in defining $E_b$. Membership
and the least element of $E_b$ are independent of the stopping rule.
In particular $s=b^4+b^3-2$ is the least element for even $b$.
The minimum of $E_4$ is 318, although $255$ satisfies $L_1$.
The [full comparison](entrance-times.md) explains the two universal
criteria in the table.

## Certified minima

The [finite checker](../formal/FirstMinimum.lean) tests the next
integer for palindromicity and stops at the first hit. Its correctness
theorem gives a witness to the first-hit predicate `First`, including
the absence of earlier positive hits. The finite calls use kernel
reduction.

* In binary the 21 smaller inputs hit within five steps. Input 20
  attains five. The [power-of-two proof](power-entrance.md) supplies
  $s=22$, which satisfies both predicates.
* In base four the 254 smaller inputs hit within sixteen steps.
  Input 199 attains sixteen. The full positive-time histogram follows.

| First addition yielding a palindrome | 1 | 2 | 3 | 4 | 5 | 11 | 16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of inputs below 255 | 89 | 80 | 48 | 22 | 5 | 5 | 5 |

* The base-four orbit of $255=3333_4$ has the prefix
  $3333,13332,103323,1033230,2023131,10002333,103323000$ in that
  base. Its sixth iterate equals the eighth iterate of 318.
  Every positive step before the meeting is clear and the common
  suffix is certified forever. At time zero, 255 is palindromic.
* Among 256 through 317, every input except 290 has a positive
  hit by step 17. The theorem `strict_quaternary_bounds` leaves
  only 290 as a possible improvement over 318 under $L_0$.
  A separate finite scan of 290 saw no palindrome through 100,000
  additions and ended with 46,096 base-four digits. Independent
  Python integer arithmetic checks this using octets containing four
  digits each. The bounded pattern search found no affine certificate.
  The [extended audit](verified/appendix-290/README.md) checks
  4,194,304 additions, reaching 1,930,794 digits without a palindrome.
  These observations leave $L_0(290)$ undecided.

## Maximal repdigits

[Repdigits.lean](../formal/Repdigits.lean) classifies every length.
Here $b=2^m$ with $m\ge1$. Put $f=b-1$, $e=b-2$ and use $`[f]^a`$
for $a$ copies of the digit. The first positive palindrome times of
$b^\ell-1$ for $\ell\ge1$ are
```math
\begin{array}{c|c}
\text{condition}&\text{first time}\\ \hline
 b=2\text{ or }\ell=1&2\\
 b\ge4,\ \ell=2,3&m+3\\
 b\ge4,\ \ell\ge4&\text{never}.
\end{array}
```
The length-zero expression gives zero, outside both predicates.

For the long case, write $\ell=k+4$ and $h=b/2$. The exact meeting is
```math
T_b^{3+(m+1)(\ell-3)}(b^\ell-1)
= T_b^{2+2(m+1)(\ell-3)}(s),\qquad s=b^4+b^3-2.
```
All positive iterates strictly before the meeting are certified
nonpalindromic. Here are the digit identities used to prove it.

1. The first two additions give $`[1][f]^{k+3}[e]`$ and
   $`[1,0][f]^{k+2}[e,f]`$. The third enters

   $$H(t)=[t,0,b-t][f]^{k+1}[b-1-t,f,t-1]$$

   at $t=1$. Double $t$ on each addition up to $h$.
2. The next two states are $`[1,0,0,0][f]^k[e,f,f,f]`$ and $D(k,1)$,
   where

   $$D(k,n)=[1,0][f]^{n+k+1}[e,f][0]^{n+2}.$$

3. From $D(k+1,n)$ enter the following word at $t=1$,

   $$Q(k,n,t)=[t,t][0]^n[b-t,f-t][f]^k[f-t,f-t][f]^n[t-1,t].$$

   Double $t$ up to $h$, then obtain $D(k,n+1)$. This consumes
   $m+1$ additions. The outer two digits on the left of $Q$ differ
   from the reverse of the outer two on the right. In $D$ and $H$
   even the endpoints differ. The earlier two states and the carry
   state are also asymmetric since $b\ge4$.
4. After $k$ such segments the orbit reaches $D(0,k+1)$, exactly
   frame `PowerBases.a` with parameter $k+1$. Its infinite continuation
   and visit time from $s$ follow from the power-of-two family.

For length three remove the middle run of $f$ in $H$. At $t=h$
the next result is six copies of $f$. For length two replace $H$
by $`[t,0,b-2t,f,t-1]`$, whose last addition yields $`[f,f,0,f,f]`$.
For length one the two iterates are $`[1,e]`$ and $`[f,f]`$. In binary
and length at least two the second iterate $`[1,0][1]^{\ell-2}[0,1]`$
is already a palindrome. The Lean proof establishes canonical digits
and each sum identity before composing the finite segments.

## Reproduction

~~~sh
python3 -B scripts/native_scan.py patterns 255 --base 4 --from-step 1 --steps 90
python3 -B scripts/native_scan.py scan --base 4 --start 1 --stop 255 --steps 16 --from-step 1
python3 -B scripts/verify_positive_steps.py
~~~

The [C++ scanner](../scripts/native_scan.cpp) retains absolute first-hit
times and limits. With `--from-step 1` it fits patterns on the suffix
starting at $T_b(n)$. The [Python driver](../scripts/native_scan.py)
computes this integer independently. Both `pattern.start_step` and
`certificate.entry_step` are relative to `pattern_origin_step`. For 255
the proof input is 510 and the relative entry step is 5, giving absolute
step 6. A zero budget with positive-time checking is an empty experiment.

The [report](../results/positive_steps.json) includes 224 maximal
repdigits, 132 controls for suffix fits and certificates, 66 odd-base
witnesses, decimal times and the two finite exclusions. The counts
and the 290 experiment are computational checks. For actual Lean
statements and checker scope see the [formal suite](formal-suite.md).
