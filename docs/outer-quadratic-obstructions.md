# Quadratic characters restrict the compatible shell bases

**English** · [简体中文](outer-quadratic-obstructions.zh-CN.md) · [Topic index](topics.md)

The exact [outer arithmetic criterion](outer-base-arithmetic.md) requires

```math
3\in\langle-2\rangle\pmod{2b+7}. \qquad\text{(1)}
```

Quadratic characters give a further universal obstruction without
constructing an outer word or a core graph. In particular:

```math
\boxed{\text{An outer shell requires }b\equiv0,2,8\pmod{12}.} \qquad\text{(2)}
```

The exact two-core-map return separately requires
$b\equiv2$ or $6\pmod{12}$. Combining the two theorems gives

```math
\boxed{\text{The compatible four-step shell architecture requires }
       b\equiv2\pmod{12}.} \qquad\text{(3)}
```

These are necessary conditions only. Statement (3) concerns the complete
architecture, including its outer equations. It does not exclude isolated
core returns in the other residue class: base 18 already has one.
The outer obstruction is independent of the eventual core period, so
it remains valid if a longer core cycle is sought inside the same shell.

## 1. Excluding the entire class six modulo twelve

Put $M=2b+7$. If $b\equiv6\pmod{12}$, then
$M\equiv19\pmod{24}$. This is a positive odd modulus coprime to six.
The standard supplementary laws for the Jacobi symbol give

```math
\left(\frac{-2}{M}\right)
=\left(\frac{-1}{M}\right)\left(\frac2M\right)=1,
\qquad
\left(\frac3M\right)=-1. \qquad\text{(4)}
```

Indeed $M\equiv3\pmod8$ makes both factors in the first product equal
to $-1$, while $M\equiv7\pmod{12}$ gives the second value. These laws
apply to a composite odd denominator as well as to a prime.

If $3\equiv(-2)^j\pmod M$ for an integer $j$, multiplicativity would
give $(3/M)=(-2/M)^j=1$, contradicting (4). Thus (1) fails throughout
this residue class. No graph exhaustion or finite base bound is used.

The earlier outer proof already excluded odd bases and bases congruent
to one modulo three. Among even residues modulo twelve, this left
$0,2,6,8$; deleting residue six proves (2). Intersecting with the
[core-base obstruction](core-base-arithmetic.md) proves (3).

## 2. Prime factors give stronger character certificates

A single Jacobi symbol for the composite $M$ can conceal obstructions
when several prime factors contribute signs that cancel. Instead reduce
(1) modulo each prime $p\mid M$. If $p=3$, then 3 is not a unit modulo
$M$ and (1) already fails. For every other prime factor, the two Legendre
symbols depend only on $p\pmod{24}$:

| $p\pmod{24}$ | $(-2/p)$ | $(3/p)$ | Necessary condition on $j$ |
| ---: | ---: | ---: | --- |
| 1 | 1 | 1 | No quadratic restriction |
| 5 | -1 | -1 | $j$ is odd |
| 7 | -1 | -1 | $j$ is odd |
| 11 | 1 | 1 | No quadratic restriction |
| 13 | -1 | 1 | $j$ is even |
| 17 | 1 | -1 | Impossible |
| 19 | 1 | -1 | Impossible |
| 23 | -1 | 1 | $j$ is even |

Consequently either of the following is a rigorous nonexistence
certificate for the specified outer shell:

1. $2b+7$ has a prime divisor congruent to 17 or 19 modulo 24.
2. $2b+7$ has both a prime divisor from residues $5,7$ and a prime
   divisor from residues $13,23$ modulo 24.

The second case would force the same exponent $j$ to be both odd and
even. For example, base 42 has $2b+7=91=7\cdot13$, so its outer
equations are excluded by this parity conflict. Prime powers cause no
exception: reducing modulo the underlying prime is already necessary.

Each forbidden prime supplies an entire progression of excluded bases:

```math
p\equiv17\text{ or }19\pmod{24},\qquad
b\equiv\frac{p-7}{2}\pmod p. \qquad\text{(5)}
```

For example, $p=17,19,41,43$ exclude respectively
$b\equiv5\pmod{17}$, $6\pmod{19}$, $17\pmod{41}$, and
$18\pmod{43}$. The exclusions remain valid after intersecting these
progressions with the necessary residue $b\equiv2\pmod{12}$.

Passing these character checks does not prove (1). Higher-order subgroup
information, and the forbidden-boundary clause in the exact outer
criterion, remain necessary.

## 3. A zero-density consequence

There is a stronger qualitative consequence when one uses a classical
theorem from analytic number theory: the sum of reciprocal primes in
each reduced residue class diverges. In particular,

```math
\sum_{p\equiv17\ (24)}\frac1p=\infty. \qquad\text{(6)}
```

This is the reciprocal-prime form of Dirichlet's theorem, not merely
the assertion that there are infinitely many such primes. To identify
the exact standard input, character orthogonality gives, as $s\downarrow1$,

```math
\sum_{p\equiv17\ (24)}p^{-s}
=\frac18\log\frac1{s-1}+O(1).
```

The principal Dirichlet $L$-function supplies the logarithmic term; the
other seven characters modulo 24 give bounded terms because their
$L$-functions are finite and nonzero at one. This standard nonvanishing
result is the analytic-number-theory input used here.

Let $S$ be any finite set of primes congruent to 17 modulo 24. For each
$p\in S$, an admissible base must avoid the single residue in (5).
The Chinese remainder theorem shows that the set avoiding these finitely
many residues has natural density

```math
\prod_{p\in S}\left(1-\frac1p\right). \qquad\text{(7)}
```

The upper density of all compatible outer bases is no greater than (7)
for every finite $S$. By (6), these products tend to zero as $S$ increases.
Hence the compatible outer bases, and therefore the compatible exact
two-core-map shell bases, have **natural density zero** among positive
integers.

This is compatible with the previously proved infinite sequence of outer
bases. An infinite set can have density zero. The conclusion does not
give a classification of the isolated core-return bases, and it does not
concern all bases possessing Lychrel numbers by other architectures.

## 4. Exact checks against the existing survey

The script
[check_outer_quadratic_obstructions.py](../scripts/check_outer_quadratic_obstructions.py)
does not perform a new base search. It reuses the already saved complete
outer decisions through base 20,000 and checks every even base against
the character certificates. The
[result record](../results/outer_quadratic_obstructions.json) reports:

- all 1,667 bases congruent to six modulo twelve have the two Jacobi
  signs in (4), and all were already recorded as having no outer shell;
- 10,000 even-base decisions agree with the obstruction tests;
- all 5,796 prime-character checks agree with independent modular
  exponentiation using Euler's criterion;
- among these even bases, 3,333 fail the unit condition, another 2,463
  have a forbidden prime character, and another 917 have incompatible
  exponent parities; these counts use the stated first-failing-check order;
- within the 1,667 tested bases congruent to two modulo twelve, the
  refined character tests reject 343; the remaining 1,324 include all
  947 actual outer successes in that residue class.

The 1,846 outer successes in the earlier survey split into 509 at residue
zero, 947 at residue two, and 390 at residue eight modulo twelve. These
finite figures audit the formulas; the universal statements and density
argument do not depend on the survey.

```bash
python3 scripts/check_outer_quadratic_obstructions.py
```

No novelty claim is made. The complete arithmetic criterion remains the
source of sufficient conditions and explicit outer words; the character
tests give shorter necessary conditions and nonexistence certificates.
